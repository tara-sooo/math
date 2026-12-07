#!/usr/bin/env bash
set -euo pipefail
source scripts/fast-ci/common.sh
verify_inputs
git diff --exit-code "$BASE" -- CurvedDudeney CurvedDudeney.lean Audit.lean AuditEnumerationFree.lean scripts/check-v5-pins.py scripts/check-v6-role-snapshots.py scripts/check-policy.py scripts/check.sh
identity > fast-ci-identity.json
echo "FAST_CI_IDENTITY $(cat fast-ci-identity.json)"
if [[ -n "${GITHUB_STEP_SUMMARY:-}" ]]; then printf '| phase | seconds | exit |\n|---|---:|---:|\n' >> "$GITHUB_STEP_SUMMARY"; fi
timed cold_dependencies cold_dependencies
python3 scripts/check-v5-pins.py
python3 scripts/check-v6-role-snapshots.py
python3 scripts/check-policy.py
timed cold_target lake build +CurvedDudeney.RoundSix
timed dependency_audit bash -o pipefail -c 'lake env lean AuditEnumerationFree.lean | tee /tmp/fast-ci-dependency-audit.log; grep -q ENUMERATION_FREE_DEPENDENCY_AUDIT_OK /tmp/fast-ci-dependency-audit.log'
timed full_build_and_audit bash scripts/check.sh
# The seed is produced only on the unchanged baseline after every check passed.
# Tar preserves symlinks, executable permissions and Lake package git metadata.
df -h .
du -sh "$HOME/.elan" .lake
timed package_seed tar -I 'zstd -T2 -3' -cf "$FAST_TMP/seed.tar.zst" -C "$HOME" .elan -C "$PWD" .lake fast-ci-identity.json
ls -lh "$FAST_TMP/seed.tar.zst"
sha256sum "$FAST_TMP/seed.tar.zst"
echo FAST_CI_SEED_OK
