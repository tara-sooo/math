"""Build the physical geometry or the full CORE-J3 import path.

All imports must resolve in the checked-in project. Never stage, substitute
or modify a Lean source. The list-only mode scans dependencies without Lean.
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


def check():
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
            sys.exit("Nonstandard dependency in project build")
        print("\n".join(report.splitlines()[-22:]))
        print("Lake build passed", *roots)


if __name__ == "__main__":
    check()
