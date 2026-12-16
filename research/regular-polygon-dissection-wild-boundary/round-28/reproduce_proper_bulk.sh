#!/usr/bin/env bash
# Independent exact replay for all period-lane bands added by Round 28.
set -euo pipefail
HERE=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)
TMP=$(mktemp -d)
trap 'rm -rf "$TMP"' EXIT
export PYTHONDONTWRITEBYTECODE=1

for pair in "2601 4000" "4001 5184" "5185 5350" "5351 8000"; do
    read -r lo hi <<<"$pair"
    python3 "$HERE/check_interval_norms.py" "$lo" "$hi" >"$TMP/cover.log"
    python3 "$HERE/audit_proper_bulk.py" "$TMP/cover.log" "$lo" "$hi"
done

for pair in "8001 15000" "15001 20000" "20001 24000" "24001 28222"; do
    read -r lo hi <<<"$pair"
    node "$HERE/fixed_shape_prefilter.js" "$lo" "$hi" 220 >"$TMP/manifest.jsonl"
    tail -1 "$TMP/manifest.jsonl"
    python3 "$HERE/check_interval_norms.py" --manifest "$TMP/manifest.jsonl" >"$TMP/cover.log"
    python3 "$HERE/audit_proper_bulk.py" "$TMP/cover.log" "$lo" "$hi" --manifest "$TMP/manifest.jsonl"
done

node "$HERE/fixed_shape_prefilter.js" 74 166 220 vertex >"$TMP/manifest.jsonl"
tail -1 "$TMP/manifest.jsonl"
python3 "$HERE/check_interval_norms.py" --manifest "$TMP/manifest.jsonl" --vertex >"$TMP/cover.log"
python3 "$HERE/audit_proper_bulk.py" "$TMP/cover.log" 74 166 --vertex --manifest "$TMP/manifest.jsonl"
