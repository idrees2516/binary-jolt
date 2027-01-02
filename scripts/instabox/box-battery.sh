#!/usr/bin/env bash
# The InstaBox battery: the whole-system release battery plus the lanes'
# benches and the Forge suite, results committed to the box's own branch.
#
# Usage (on the InstaBox host, from the repo root):
#   scripts/instabox/box-battery.sh <boxid>            # full run
#   scripts/instabox/box-battery.sh <boxid> --quick     # the smoke subset
#
# The results land in docs/reports/<boxid>-battery.md and the branch
# ibk_<boxid> (the established pattern: the box's results branch), so a
# sort-by-recency shows the box's own reading next to the lane's reports.
set -euo pipefail

BOX_ID="${1:?usage: box-battery.sh <boxid> [--quick]}"
MODE="${2:-full}"
BRANCH="ibk_${BOX_ID}"
REPORT="docs/reports/${BOX_ID}-battery.md"
export RUSTFLAGS="-C target-feature=+avx2,+pclmulqdq"

echo "== box battery for ${BOX_ID} (mode: ${MODE}) =="

git checkout proof-aggregation
git checkout -B "${BRANCH}" 2>/dev/null || git checkout "${BRANCH}"

mkdir -p docs/reports
{
  echo "# The ${BOX_ID} battery"
  echo
  echo "Date: $(date -u +%Y-%m-%d). Host: ${BOX_ID}, the InstaBox box. Release,"
  echo "locked, the battery's pinned RUSTFLAGS. The base-commit comparison the"
  echo "recycled sandbox could not finish (disk) runs here."
  echo
} > "${REPORT}"

run() {
  echo "\$ $*" | tee -a "${REPORT}"
  "$@" 2>&1 | tee -a "${REPORT}" | tail -5
}

if [ "${MODE}" = "--quick" ]; then
  run cargo check --locked -p binary-jolt-aggproof -p binary-jolt-guan
  run cargo test --release --locked -p binary-jolt-aggproof -p binary-jolt-guan \
    -p binary-jolt-verifier --lib -- format
else
  # 1. The whole-system battery (the release profile the battery pins).
  run cargo test --release --locked --workspace \
    --exclude binary-jolt-bench-prod --exclude binary-jolt-cuda
  # 2. The base-commit comparison (the disk-filling open item of the
  #    battery triage): the verifier, isa and transcript crates alone.
  run cargo test --release --locked -p binary-jolt-verifier -p binary-jolt-isa \
    -p binary-jolt-transcript
  # 3. The lanes' benches (the aggregate, kestrel and guan readings).
  run cargo bench --locked -p binary-jolt-aggproof -- --quick
  run cargo run --release --locked -p binary-jolt-guan --example throughput -- --quick
  # 4. The Forge suite (gas included) when the box carries foundry.
  if command -v forge >/dev/null 2>&1; then
    ( cd evm && run forge test --gas-report )
  else
    echo "forge absent on this box — the evm suite skipped" | tee -a "${REPORT}"
  fi
fi

git add "${REPORT}"
git commit -q -m "battery(${BOX_ID}): the box's own reading — $(date -u +%Y-%m-%d)" \
  || echo "nothing to commit (clean reading)"
echo "== results in ${REPORT} on branch ${BRANCH} =="
