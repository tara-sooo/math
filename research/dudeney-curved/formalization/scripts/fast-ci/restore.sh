#!/usr/bin/env bash
set -euo pipefail
source scripts/fast-ci/common.sh
verify_inputs
identity > "$FAST_TMP/expected.json"
echo "FAST_CI_IDENTITY $(cat "$FAST_TMP/expected.json")"
if [[ -n "${GITHUB_STEP_SUMMARY:-}" ]]; then printf '| phase | seconds | exit |\n|---|---:|---:|\n' >> "$GITHUB_STEP_SUMMARY"; fi
readarray -t cfg < <(python3 - <<'PY'
import json
c=json.load(open('fast-ci-request.json'))
print(c.get('seed_run',0))
print(c.get('seed_commit',''))
print(str(c.get('require_seed',False)).lower())
print(c.get('mode','fast'))
PY
)
run="${cfg[0]}"
producer="${cfg[1]}"
required="${cfg[2]}"
mode="${cfg[3]}"
[[ "$run" =~ ^[0-9]+$ && "$producer" =~ ^[a-f0-9]{40}$ && "$required" =~ ^(true|false)$ && "$mode" =~ ^(fast|full)$ ]]
restore_seed() {
  local state conclusion
  for ((i=0; i<90; i++)); do
    state=$(gh api "repos/$GITHUB_REPOSITORY/actions/runs/$run") || return 1
    # Only the designated producer and exact producer commit are allowed.
    jq -e --arg sha "$producer" '.head_sha == $sha and .head_branch == "research/dudeney-curved-formalization-fast-ci" and .name == "Curved Dudeney fast CI seed"' <<< "$state" >/dev/null || return 1
    if [[ $(jq -r .status <<< "$state") == completed ]]; then
      conclusion=$(jq -r .conclusion <<< "$state")
      [[ "$conclusion" == success ]] || return 1
      break
    fi
    [[ "$required" == true ]] || return 1
    echo "FAST_CI_SEED_WAIT run=$run iteration=$i"
    sleep 20
  done
  [[ "${conclusion:-}" == success ]] || return 1
  mkdir -p "$FAST_TMP/download"
  gh run download "$run" -R "$GITHUB_REPOSITORY" -n dudeney-fast-ci-v1 -D "$FAST_TMP/download" || return 1
  local archive="$FAST_TMP/download/seed.tar.zst"
  tar -I zstd -xOf "$archive" fast-ci-identity.json > "$FAST_TMP/actual.json" || return 1
  cmp "$FAST_TMP/expected.json" "$FAST_TMP/actual.json" || return 1
  # The trusted producer archive contains .elan and .lake; no role source is overwritten.
  tar -I zstd --no-same-owner -xf "$archive" -C "$HOME" .elan || return 1
  tar -I zstd --no-same-owner -xf "$archive" -C "$PWD" .lake || return 1
  rm -f "$archive"
  lean --version || return 1
  python3 scripts/check-policy.py || return 1
  echo "FAST_CI_SEED_HIT run=$run producer=$producer ref=$GITHUB_REF sha=$GITHUB_SHA"
}
if [[ "$mode" == fast ]] && timed restore_seed restore_seed; then
  :
else
  if [[ "$required" == true ]]; then echo "Required seed was unavailable"; exit 1; fi
  echo "FAST_CI_SEED_MISS mode=$mode"
  # Only disposable GitHub-hosted job paths, never user worktrees.
  rm -rf .lake "$HOME/.elan" "$FAST_TMP/download"
  timed cold_dependencies cold_dependencies
fi
python3 scripts/check-v5-pins.py
python3 scripts/check-policy.py
echo "$HOME/.elan/bin" >> "$GITHUB_PATH"
