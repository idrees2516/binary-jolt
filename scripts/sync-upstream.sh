#!/usr/bin/env bash
# Pull a16z/binary-jolt (the upstream) into this fork and, by default, push.
#
# usage:
#   bash scripts/sync-upstream.sh             # fetch, merge, quick-check, push
#   bash scripts/sync-upstream.sh --no-push    # fetch and merge, keep the result local
#   bash scripts/sync-upstream.sh --status     # report drift between origin and upstream
#
# The fork model (see FORK.md): origin is this fork, upstream is
# https://github.com/a16z/binary-jolt. Their changes flow in as merge commits on
# main; our changes flow out through origin, which is public. The scheduled
# upstream-sync.yml workflow runs the same merge on GitHub Actions and pushes
# with the repository's GITHUB_TOKEN, so upstream commits land here even when
# nobody runs this script. A conflicting merge stops here (or fails red in the
# workflow) and waits for a human resolution; it is never forced.
set -euo pipefail
cd -- "$(dirname -- "${BASH_SOURCE[0]}")/.."

BRANCH=${BRANCH:-main}
NO_PUSH=0
STATUS=0
for arg in "$@"; do
    case "$arg" in
        --no-push) NO_PUSH=1 ;;
        --status) STATUS=1 ;;
        *) printf 'unknown flag %s\n' "$arg" >&2; exit 2 ;;
    esac
done

command -v git >/dev/null
git remote add upstream https://github.com/a16z/binary-jolt.git 2>/dev/null || true
git fetch --quiet upstream main
git fetch --quiet origin "$BRANCH"

if [[ $STATUS == 1 ]]; then
    ahead=$(git rev-list --count "origin/$BRANCH..upstream/main")
    behind=$(git rev-list --count "upstream/main..origin/$BRANCH")
    printf 'upstream/main is %s commits ahead of origin/%s; we are %s ahead of them\n' \
        "$ahead" "$BRANCH" "$behind"
    git log --oneline "origin/$BRANCH..upstream/main" | head -10
    exit 0
fi

git checkout --quiet "$BRANCH"
# Never silently discard local work: only fast-forward to origin first.
if [[ $(git rev-parse HEAD) != "$(git rev-parse "origin/$BRANCH")" ]]; then
    if git merge-base --is-ancestor HEAD "origin/$BRANCH"; then
        git reset --hard "origin/$BRANCH"
    else
        printf 'local %s has commits origin/%s lacks; resolve by hand\n' "$BRANCH" "$BRANCH" >&2
        exit 1
    fi
fi

if git merge-base --is-ancestor upstream/main HEAD; then
    printf 'upstream/main is already merged into %s\n' "$BRANCH"
else
    git merge --no-edit upstream/main
    printf 'merged upstream/main into %s\n' "$BRANCH"
fi

# A quick compile gate over the crates the syncs touch most; skip silently
# when no toolchain is present (the upstream-sync workflow runs CI separately).
if command -v cargo >/dev/null 2>&1; then
    cargo check -q --locked -p binary-jolt-planner -p binary-jolt-verifier \
        -p binary-jolt-keccak
fi

if [[ $NO_PUSH == 0 ]]; then
    git push origin "$BRANCH"
    printf 'pushed %s to origin\n' "$BRANCH"
fi
