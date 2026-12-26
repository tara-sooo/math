"""Check the integration drafts on their intended import paths in a disposable checkout.

Use only in a disposable checkout. Existing modules take precedence. No
proof body or import list is edited. A list-only run never invokes Lean.
"""
from pathlib import Path
import argparse
import re
import subprocess
import sys
import tempfile

geometry = ["RegularJordan.ActualLocalAngle", "RegularJordan.ActualHorizontalOneBoundary",
            "RegularJordan.ActualCapRegularRows", "audit.PhysicalGapBundle"]
parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument("--full", action="store_true")
parser.add_argument("--list-only", action="store_true")
args = parser.parse_args()
roots = ["RegularJordan.CoreJordanFour"] if args.full else geometry
staged = {}
seen = set()

def visit(module):
    if module in seen:
        return
    seen.add(module)
    path = Path(*module.split(".")).with_suffix(".lean")
    if not path.exists():
        if path.parts[0] not in {"RegularJordan", "audit"}:
            return
        candidates = sorted(Path("wip").glob("*/" + path.name))
        if len(candidates) != 1:
            sys.exit(f"{path} needs a unique source, found {candidates}")
        with path.open("xb") as out:
            staged[path] = candidates[0]
            out.write(candidates[0].read_bytes())
    for name in re.findall(r"^import +([\w.]+)", path.read_text(), re.M):
        visit(name)

def check():
    for name in roots:
        visit(name)
    for path, source in staged.items():
        print(f"{path} from {source}", flush=True)
    with tempfile.TemporaryDirectory() as temp:
        order = Path(temp) / "sources"
        with order.open("w") as f:
            subprocess.run([sys.executable, "tools/replay_checkpoint.py", "--list-only", *roots],
                           check=True, stdout=f)
        print(order.read_text().splitlines()[0], flush=True)
        if args.list_only:
            return
        log = Path(temp) / "build.log"
        with log.open("w") as f:
            result = subprocess.run(["lake", "build", *("+" + n for n in roots)],
                                    stdout=f, stderr=subprocess.STDOUT)
        report = log.read_text()
        if result.returncode:
            errors = re.split(r"(?m)^error: ", report)[1:]
            for entry in errors:
                print("error:", re.split(r"(?m)^(?:[✔ℹ✖⚠]|info:|trace:)", entry)[0][:1600].rstrip())
            if not errors:
                print(report[-2400:])
            sys.stdout.flush()
            subprocess.run(["lake", "env", "python3", "tools/diagnose_imports.py", str(order)])
            sys.exit(result.returncode)
        if re.search(r"sorryAx|ofReduceBool|implementedBy", report):
            sys.exit("Nonstandard dependency in staged check")
        print("\n".join(report.splitlines()[-22:]))
        print("Staged Lake build passed", *roots)

try:
    check()
finally:
    for path, source in staged.items():
        if path.exists() and path.read_bytes() == source.read_bytes():
            path.unlink()
