#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
lean --version
lake --version
python3 scripts/check-policy.py
lake env lean CurvedDudeney/Statement.lean
lake build
lake env lean Audit.lean | tee audit.log
python3 scripts/check-policy.py audit.log
