#!/usr/bin/env bash
# Shared immutable cache identity and timing.
set -euo pipefail
BASE=3ddf1c523f5dfb93fac3f038b72909775ff32b9e
export BASE
export PATH="$HOME/.elan/bin:$PATH"
export ELAN_HOME="$HOME/.elan"
FAST_TMP="${RUNNER_TEMP:-/tmp}/dudeney-fast-ci"
mkdir -p "$FAST_TMP"
timed() {
  local label="$1"; shift
  local start end rc=0
  start=$(date +%s)
  "$@" || rc=$?
  end=$(date +%s)
  echo "FAST_CI_TIME $label seconds=$((end-start)) exit=$rc"
  if [[ -n "${GITHUB_STEP_SUMMARY:-}" ]]; then
    printf '| %s | %s | %s |\n' "$label" "$((end-start))" "$rc" >> "$GITHUB_STEP_SUMMARY"
  fi
  return "$rc"
}
identity() {
  python3 - <<'PY'
import hashlib,json,os,platform,pathlib
files = ['lean-toolchain','lakefile.toml','lake-manifest.json']
print(json.dumps(dict(schema=1,base=os.environ['BASE'],lean=pathlib.Path(files[0]).read_text().strip(),
  system=platform.system(),arch=platform.machine(),image=os.environ.get('ImageOS',''),
  pins={x:hashlib.sha256(pathlib.Path(x).read_bytes()).hexdigest() for x in files}),sort_keys=True))
PY
}
verify_inputs() {
  git merge-base --is-ancestor "$BASE" HEAD
  git diff --exit-code "$BASE" -- lean-toolchain lakefile.toml lake-manifest.json CurvedDudeney/Statement.lean
}
install_lean() {
  curl -fsSL https://raw.githubusercontent.com/leanprover/elan/master/elan-init.sh | sh -s -- -y --default-toolchain none
  lean --version
}
cold_dependencies() {
  install_lean
  lake exe cache get
}
