#!/usr/bin/env bash
set -euo pipefail
root="$(git rev-parse --show-toplevel)"
cd "$root"
lean --version
lake --version
test "$(cat lean-toolchain)" = "leanprover/lean4:v4.33.1"
test "$(git -C .lake/packages/mathlib rev-parse HEAD)" = "0df444a360eaa60ab8c11dca51a86af692955474"
lake env lean "$root/research/dudeney-curved/statement-audit/Statement.lean"
