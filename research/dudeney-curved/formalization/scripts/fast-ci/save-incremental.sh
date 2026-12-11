#!/usr/bin/env bash
set -euo pipefail
source scripts/fast-ci/common.sh
d="$RUNNER_TEMP/dudeney-incremental"
mkdir -p "$d"
identity > "$d/identity.json"
python3 scripts/fast-ci/source-state.py write "$d/sources.json"
timed branch_pack tar -I 'zstd -T2 -3' -cf "$d/core.tar.zst" .lake/build .lake/packages/schoenflies-lean/.lake/build
echo "FAST_CI_BRANCH_ARCHIVE_BYTES $(stat -c %s "$d/core.tar.zst")"
