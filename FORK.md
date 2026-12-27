# This fork of Binary Jolt

This repository is a fork of [a16z/binary-jolt](https://github.com/a16z/binary-jolt) that
carries our lanes on top of the upstream history. The histories are shared: our first
commits sit directly on upstream's `Initial import of Binary Jolt`, and every upstream
release lands here as a merge commit on `main`. Nothing is rebased and nothing is forced.

## Remotes

| Remote | Repository | Role |
| --- | --- | --- |
| `origin` | `https://github.com/idrees2516/binary-jolt.git` | This fork. Public; our work and the merged upstream waves live here. |
| `upstream` | `https://github.com/a16z/binary-jolt.git` | a16z's Binary Jolt. Their `main` is the source of truth for their changes. |

## How their changes come in

Two mechanisms, both merge-based, both non-destructive:

1. **The scheduled workflow** `.github/workflows/upstream-sync.yml` runs every six hours
   on GitHub Actions, merges `upstream/main` into `main` and pushes with the
   repository's `GITHUB_TOKEN`. When nothing new is upstream the run is a no-op; when
   the merge conflicts, the run fails red and waits for a human resolution.
2. **The local driver** `scripts/sync-upstream.sh`:

   ```sh
   bash scripts/sync-upstream.sh           # fetch, merge, quick check, push
   bash scripts/sync-upstream.sh --no-push # merge and keep the result local
   bash scripts/sync-upstream.sh --status   # how far ahead is upstream?
   ```

After a sync, the generated admission artifacts (the family-level inputs and the
soundness certificate) must be regenerated against the merged sources on a full host —
see `REPRODUCING.md`, "Regenerating the generated artifacts".

## How our changes flow out

`main` is public on `origin`, so a16z (or anyone) can consume our lanes as merge
candidates: the magnetar, router, SHRINCS, SHA-256, BEEP, WHIR-set-switch and Kestrel
lanes all live as ordinary commits on `main`. The lane branch `magnetar-flock` is kept
as a merge tip of the lane history and is updated with each upstream wave.

## Branch map

| Branch | Content |
| --- | --- |
| `main` | Upstream history + every one of our lanes, integrated. |
| `magnetar-flock` | The lane branch: the lane commits and the upstream waves merged in. |
| `upstream/*` | Read-only remote-tracking branches of a16z's repository. |

## Reproducibility

`REPRODUCING.md` is the entry point: pinned toolchain, locked dependencies, the exact
benchmark commands and the recorded results our reports cite.
