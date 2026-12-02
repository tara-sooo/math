#!/usr/bin/env bash
# Proposed isolated E check. Run from an existing configured math checkout.
# This does not install a second toolchain or modify the root targets.
set -euo pipefail
cd "$(git rev-parse --show-toplevel)"
test "$(cat lean-toolchain)" = "leanprover/lean4:v4.33.1"
lake env lean --version
for f in FoundationDraft.lean FoundationRound2Draft.lean FoundationRound3Draft.lean; do
  echo "=== Dudeney E: $f ==="
  lake env lean "research/dudeney-reflections/E/$f"
done
# Inspect the actual #print axioms outputs for the standard allowed subset.
