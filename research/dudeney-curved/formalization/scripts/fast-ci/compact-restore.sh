#!/usr/bin/env bash
set -euo pipefail
source scripts/fast-ci/common.sh
verify_inputs
git diff --exit-code "$BASE" -- Audit.lean AuditEnumerationFree.lean scripts/check-policy.py scripts/check-v5-pins.py scripts/check.sh
work="$RUNNER_TEMP/dudeney-compact-consumer"
mkdir -p "$work"
identity > "$work/expected.json"
readarray -t cfg < <(python3 - <<'PY'
import json
c=json.load(open('fast-ci-request.json'))
print(c.get('compact_run',0))
print(c.get('compact_commit',''))
print(c.get('strategy','official'))
print(str(c.get('require_seed',False)).lower())
print(c.get('mode','fast'))
PY
)
run="${cfg[0]}"
producer="${cfg[1]}"
strategy="${cfg[2]}"
required="${cfg[3]}"
mode="${cfg[4]}"
[[ "$run" =~ ^[0-9]+$ && "$producer" =~ ^[a-f0-9]{40}$ && "$strategy" =~ ^(official|split|targeted|legacy|shallow)$ && "$required" =~ ^(true|false)$ && "$mode" =~ ^(fast|full)$ ]]
if [[ "$mode" == full || "$strategy" == legacy ]]; then
  exec bash scripts/fast-ci/restore.sh
fi
rx() { python3 -c 'import pathlib; print(sum(int(p.read_text()) for p in pathlib.Path("/sys/class/net").glob("*/statistics/rx_bytes") if p.parents[1].name!="lo"))'; }
start=$(date +%s)
network_start=$(rx)
seed_ready() {
  local state
  for ((i=0;i<90;i++)); do
    state=$(gh api "repos/$GITHUB_REPOSITORY/actions/runs/$run") || return 1
    jq -e --arg sha "$producer" '.head_sha == $sha and .head_branch == "research/dudeney-curved-formalization-fast-ci" and .name == "Dudeney fast CI compact seed"' <<< "$state" >/dev/null || return 1
    if [[ $(jq -r .status <<< "$state") == completed ]]; then
      [[ $(jq -r .conclusion <<< "$state") == success ]] || return 1
      return 0
    fi
    [[ "$required" == true ]] || return 1
    sleep 20
  done
  return 1
}
fetch_part() {
  local part="$1"
  mkdir -p "$work/$part/download" "$work/$part/stage" || return 1
  timed "${part}_download" gh run download "$run" -R "$GITHUB_REPOSITORY" -n "dudeney-compact-$part-v2" -D "$work/$part/download" || return 1
  local archive="$work/$part/download/$part.tar.zst"
  echo "FAST_CI_TRANSFER_BYTES $part $(stat -c %s "$archive")"
  timed "${part}_unpack" tar -I zstd --no-same-owner -xf "$archive" -C "$work/$part/stage" || return 1
  cmp "$work/expected.json" "$work/$part/stage/fast-ci-identity.json" || return 1
  rm "$archive"
}
official_deps() {
  if [[ "$strategy" == shallow ]]; then
    timed install_lean install_lean & local a=$!
    timed shallow_checkout python3 scripts/fast-ci/shallow-deps.py & local b=$!
    local rc=0
    wait "$a" || rc=1
    wait "$b" || rc=1
    [[ "$rc" == 0 ]] || return 1
  else
    timed install_lean install_lean || return 1
  fi
  if [[ "$strategy" == targeted ]]; then
    # Statement imports Mathlib, hence RoundSix's exact Mathlib root is Mathlib.
    timed mathlib_cache lake exe cache get Mathlib || return 1
  else
    timed mathlib_cache lake exe cache get || return 1
  fi
  if [[ -d "$HOME/.cache/mathlib" ]]; then
    echo "FAST_CI_MATHLIB_LOCAL_BYTES $(du -sb "$HOME/.cache/mathlib" | cut -f1)"
  fi
}
branch_core="$RUNNER_TEMP/dudeney-incremental"
use_branch=false
if [[ -f "$branch_core/core.tar.zst" && -f "$branch_core/identity.json" && -f "$branch_core/sources.json" ]] && cmp "$work/expected.json" "$branch_core/identity.json"; then
  if python3 scripts/fast-ci/source-state.py validate "$branch_core/sources.json"; then use_branch=true; fi
fi
restore_branch() {
  mkdir -p "$work/core/stage"
  echo "FAST_CI_BRANCH_ARCHIVE_BYTES $(stat -c %s "$branch_core/core.tar.zst")"
  timed branch_unpack tar -I zstd --no-same-owner -xf "$branch_core/core.tar.zst" -C "$work/core/stage" || return 1
  cp "$branch_core/sources.json" "$work/restored-sources.json" || return 1
  echo FAST_CI_INCREMENTAL_HIT
}
setup_env() {
  if [[ "${FAST_CI_ENV_HIT:-}" == true && "$strategy" != split ]] && [[ -f "$RUNNER_TEMP/dudeney-env/identity.json" ]] && cmp "$work/expected.json" "$RUNNER_TEMP/dudeney-env/identity.json"; then
    if lean --version | grep -F 'version 4.32.2' && python3 scripts/check-policy.py; then
      echo FAST_CI_ENV_CACHE_HIT
      return 0
    fi
    echo FAST_CI_ENV_CACHE_INVALID
    rm -rf .lake "$HOME/.elan"
  fi
  if [[ "$strategy" == split ]]; then
    fetch_part toolchain & local a=$!
    fetch_part deps & local b=$!
    local rc=0
    wait "$a" || rc=1
    wait "$b" || rc=1
    [[ $rc == 0 ]] || return 1
    rm -rf "$HOME/.elan" .lake
    mv "$work/toolchain/stage/.elan" "$HOME/.elan" || return 1
    mkdir -p .lake
    mv "$work/deps/stage/.lake/packages" .lake/packages || return 1
  else
    timed official_dependencies official_deps || return 1
  fi
}
setup_core() {
  if [[ "$use_branch" == true ]]; then
    restore_branch || return 1
  else
    fetch_part core || return 1
  fi
}
# Start official dependency acquisition even while the initial producer finishes.
# Production runs do not wait: a missing seed falls back to cold build.
if [[ "$strategy" != split ]]; then
  setup_env & env_pid=$!
else
  env_pid=""
fi
wait_begin=$(date +%s)
ready=false
env_ok=false
if [[ "$use_branch" == true && "$strategy" != split ]] || seed_ready; then ready=true; fi
echo "FAST_CI_TIME compact_wait seconds=$(($(date +%s)-wait_begin)) exit=0"
if [[ "$ready" == true ]]; then
  setup_core & core_pid=$!
  if [[ -z "$env_pid" ]]; then setup_env & env_pid=$!; fi
  env_ok=false
  core_ok=false
  if wait "$env_pid"; then env_ok=true; fi
  if wait "$core_pid"; then core_ok=true; fi
  if [[ "$env_ok" == true && "$core_ok" == true ]]; then
    # Overlay only producer/branch build products after pinned dependency checkout.
    mkdir -p .lake/build .lake/packages/schoenflies-lean/.lake/build
    cp -a "$work/core/stage/.lake/build/." .lake/build/
    cp -a "$work/core/stage/.lake/packages/schoenflies-lean/.lake/build/." .lake/packages/schoenflies-lean/.lake/build/
    if [[ -f "$work/restored-sources.json" ]]; then
      cp "$work/restored-sources.json" "$FAST_TMP/restored-sources.json"
    fi
    echo "FAST_CI_COMPACT_HIT strategy=$strategy run=$run ref=$GITHUB_REF sha=$GITHUB_SHA branch_core=$use_branch"
  else
    ready=false
  fi
else
  if [[ -n "$env_pid" ]] && wait "$env_pid"; then env_ok=true; fi
fi
if [[ "$ready" == false ]]; then
  if [[ "$required" == true ]]; then echo "Required compact seed unavailable"; exit 1; fi
  echo "FAST_CI_COMPACT_MISS strategy=$strategy"
  # A missing core need not discard an already restored pinned environment.
  # The final pin checks and Lake source build still run in either case.
  if [[ "$env_ok" == true ]]; then
    echo FAST_CI_REUSE_DEPENDENCIES_ON_MISS
    rm -rf .lake/build
  else
    rm -rf .lake "$HOME/.elan"
    timed cold_dependencies bash -euo pipefail -c 'source scripts/fast-ci/common.sh; cold_dependencies'
  fi
fi
lean --version | grep -F 'version 4.32.2'
python3 scripts/check-v5-pins.py
python3 scripts/check-policy.py
echo "$HOME/.elan/bin" >> "$GITHUB_PATH"
echo "FAST_CI_NET_RX_BYTES $(( $(rx)-network_start ))"
echo "FAST_CI_TIME compact_restore seconds=$(($(date +%s)-start)) exit=0"
