#!/usr/bin/env bash
set -euo pipefail
source scripts/fast-ci/common.sh
verify_inputs
git diff --exit-code "$BASE" -- CurvedDudeney CurvedDudeney.lean Audit.lean AuditEnumerationFree.lean scripts/check.sh scripts/check-policy.py
out="$RUNNER_TEMP/dudeney-compact"
mkdir -p "$out/old" "$out/stage"
gh api "repos/$GITHUB_REPOSITORY/actions/runs/47816458916" | jq -e '.head_sha == "68575dc6359f35e7f031db9ad73f2648de05b7e8" and .conclusion == "success"' >/dev/null
timed old_download gh run download 47816458916 -R "$GITHUB_REPOSITORY" -n dudeney-fast-ci-v1 -D "$out/old"
echo "fdcee1c5ee622889eb81587684f155e0d27cb4d285eda556776f09d01b87f2b3  $out/old/seed.tar.zst" | sha256sum -c -
timed old_unpack tar -I zstd -xf "$out/old/seed.tar.zst" -C "$out/stage"
rm "$out/old/seed.tar.zst"
identity > "$out/expected"
cmp "$out/expected" "$out/stage/fast-ci-identity.json"
python3 scripts/fast-ci/inventory.py "$out/stage"
# Preserve all Lake traces and products for first-party and non-Mathlib
# Schoenflies. Official cache reconstructs the other pinned packages.
cd "$out/stage"
timed core_pack tar -I 'zstd -T2 -3' -cf "$out/core.tar.zst" fast-ci-identity.json .lake/build .lake/packages/schoenflies-lean/.lake/build
timed toolchain_pack tar -I 'zstd -T2 -3' -cf "$out/toolchain.tar.zst" fast-ci-identity.json .elan
timed deps_pack tar -I 'zstd -T2 -3' --exclude=.lake/packages/schoenflies-lean/.lake/build -cf "$out/deps.tar.zst" fast-ci-identity.json .lake/packages
for f in "$out/"*.tar.zst; do
  echo "FAST_CI_ARCHIVE $(basename "$f") $(stat -c %s "$f")"
  sha256sum "$f"
done
echo FAST_CI_COMPACT_SEED_OK
