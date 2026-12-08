#!/usr/bin/env python3
"""Targeted Lake builds; no use of raw oleans without checking imports."""
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import time

BASE = "3ddf1c523f5dfb93fac3f038b72909775ff32b9e"
ROOT = Path.cwd()
config = json.loads(Path("fast-ci-request.json").read_text())
tmp = Path(os.environ.get("RUNNER_TEMP", "/tmp")) / "dudeney-fast-ci"
tmp.mkdir(parents=True, exist_ok=True)
module_re = re.compile(r"CurvedDudeney(?:\.[A-Za-z_][A-Za-z_0-9']*)*\Z")
mode = config.get("mode", "fast")
if mode not in ("fast", "full"):
    raise SystemExit("invalid mode")

def run(label, args, expected_failure=False, required_marker=None):
    print("FAST_CI_COMMAND", label, repr(args), flush=True)
    start = time.monotonic()
    lines = []
    with subprocess.Popen(args, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True, errors="replace") as proc:
        for line in proc.stdout:
            print(line, end="", flush=True)
            lines.append(line)
        rc = proc.wait()
    log = "".join(lines)
    (tmp / (label + ".log")).write_text(log)
    seconds = round(time.monotonic() - start, 3)
    diagnostics = [x.strip() for x in lines if re.search(r"\b(?:error|warning):", x)]
    built = sorted(set(re.findall(r"\bBuilt (CurvedDudeney(?:\.[\w']+)*)\s", log)))
    print(f"FAST_CI_TIME {label} seconds={seconds} exit={rc}", flush=True)
    print("FAST_CI_BUILT", label, json.dumps(built), flush=True)
    print("FAST_CI_DIAGNOSTICS", label, json.dumps(diagnostics[:80], ensure_ascii=False), flush=True)
    if os.environ.get("GITHUB_STEP_SUMMARY"):
        with open(os.environ["GITHUB_STEP_SUMMARY"], "a") as f:
            print(f"| {label} | {seconds} | {rc} |", file=f)
    if expected_failure:
        if rc == 0 or not re.search(r"(?i)type mismatch|application type mismatch", log):
            raise SystemExit("negative control did not report the expected type error")
    elif rc:
        raise SystemExit(rc)
    if required_marker and required_marker not in log:
        raise SystemExit(f"missing validation marker: {required_marker}")
    return built

def checked_module(name):
    if not isinstance(name, str) or not module_re.fullmatch(name):
        raise SystemExit(f"invalid module: {name!r}")
    if not Path(name.replace(".", "/") + ".lean").is_file():
        raise SystemExit(f"missing source: {name}")
    return name

def invalidate(path):
    stem = Path(path).with_suffix("")
    for base in (Path(".lake/build/lib/lean"), Path(".lake/build/ir")):
        for candidate in (base / stem).parent.glob(stem.name + ".*"):
            if candidate.is_file() or candidate.is_symlink():
                candidate.unlink()
                print("FAST_CI_INVALIDATE", candidate, flush=True)

raw = subprocess.check_output(["git", "diff", "--relative", "--name-only", "--no-renames", "-z", BASE, "--", "CurvedDudeney", "CurvedDudeney.lean"])
changed = sorted(x for x in raw.decode().split("\0") if x.endswith(".lean"))
print("FAST_CI_CHANGED", json.dumps(changed), flush=True)
# A branch cache can be newer than BASE: compare against its own exact
# source state, including files reverted to baseline, renamed or deleted.
restored = tmp / "restored-sources.json"
if restored.is_file():
    import hashlib
    import importlib.util
    spec = importlib.util.spec_from_file_location("source_state", ROOT / "scripts/fast-ci/source-state.py")
    state = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(state)
    old = state.read(restored)["sources"]
    now = state.sources()
    invalid = sorted(p for p in set(old) | set(now) if old.get(p) != now.get(p))
else:
    invalid = changed
print("FAST_CI_STALE", json.dumps(invalid), flush=True)
for path in invalid:
    invalidate(path)
auto = [p[:-5].replace("/", ".") for p in changed if Path(p).is_file()]
# Explicit targets can narrow an iteration; with no targets all changed modules are checked.
targets = config.get("targets") or auto or ["CurvedDudeney.RoundSix"]
if not isinstance(targets, list):
    raise SystemExit("targets must be a list")
if mode == "full":
    targets = sorted(set(targets + auto))
targets = list(dict.fromkeys(checked_module(x) for x in targets))
print("FAST_CI_TARGETS", json.dumps(targets), flush=True)
run("target", ["lake", "build", *["+" + x for x in targets]])

probes = config.get("probes", [])
if not isinstance(probes, list):
    raise SystemExit("probes must be a list")
for i, probe in enumerate(probes):
    if not isinstance(probe, str) or not re.fullmatch(r"fast-ci-probes/[A-Za-z0-9_/-]+\.lean", probe) or ".." in Path(probe).parts:
        raise SystemExit(f"invalid probe path: {probe}")
    path = Path(probe)
    if not path.is_file() or not path.resolve().is_relative_to(ROOT / "fast-ci-probes"):
        raise SystemExit(f"missing/invalid probe: {probe}")
    # Materialize as a runner-local library module. Lake, not a regex parser,
    # resolves ALL imports and checks dependency traces and warning settings.
    name = f"CurvedDudeney.FastCIProbe{i}"
    local = Path(name.replace(".", "/") + ".lean")
    if local.exists():
        raise SystemExit(f"probe destination already exists: {local}")
    print("FAST_CI_PROBE", probe, "->", local, flush=True)
    try:
        local.write_bytes(path.read_bytes())
        run(f"probe_{i}", ["lake", "build", "+" + name])
    finally:
        local.unlink(missing_ok=True)
        invalidate(str(local))

if config.get("self_test", False):
    # Runner-local synthetic module, not a mathematical proof or committed fixture.
    path = Path("CurvedDudeney/FastCIControl.lean")
    if path.exists():
        raise SystemExit("self-test path already exists")
    target = ["lake", "build", "+CurvedDudeney.FastCIControl"]
    try:
        path.write_text("import CurvedDudeney.RoundSix\n#check Nat\nexample : Nat := 1\n")
        run("control_initial", target)
        path.write_text("import CurvedDudeney.RoundSix\n#check Nat\nexample : Nat := True\n")
        run("control_bad", target, expected_failure=True)
        path.write_text("import CurvedDudeney.RoundSix\n#check Nat\nexample : Nat := 2\n")
        built = run("control_fixed", target)
        if built != ["CurvedDudeney.FastCIControl"]:
            raise SystemExit(f"unexpected rebuilt modules: {built}")
        print("FAST_CI_NEGATIVE_AND_INCREMENTAL_OK", flush=True)
    finally:
        path.unlink(missing_ok=True)
        invalidate(str(path))

if mode == "full":
    run("full_original", ["bash", "scripts/check.sh"])
    run("full_dependency_audit", ["lake", "env", "lean", "AuditEnumerationFree.lean"], required_marker="ENUMERATION_FREE_DEPENDENCY_AUDIT_OK")
    # Include new role modules that are not yet imported by the common root.
    source = Path("Audit.lean").read_text()
    imports = "".join("import " + x + "\n" for x in targets if x != "CurvedDudeney")
    full = tmp / "FastCIFullAudit.lean"
    full.write_text(source.replace("import CurvedDudeney\n", "import CurvedDudeney\n" + imports, 1))
    run("full_extended_axioms", ["lake", "env", "lean", str(full)], required_marker="FIRST_PARTY_AXIOM_AUDIT_OK")
print("FAST_CI_OK", flush=True)
