"""Additional diagnostics after a strict build has already failed.

Read the ordered output of replay_checkpoint.py --list-only. Try blocked
imports in an ephemeral staging area. Never reuse these outputs for checks.
"""
from pathlib import Path
import os
import shutil
import subprocess
import sys
import tempfile

with tempfile.TemporaryDirectory() as temp:
    dest = Path(temp) / "lean"
    shutil.copytree(".lake/build/lib/lean", dest, symlinks=True)
    env = {**os.environ, "LEAN_PATH": str(dest) + os.pathsep + os.environ["LEAN_PATH"]}
    for source in Path(sys.argv[1]).read_text().splitlines()[1:]:
        module = source.split()[0]
        base = Path(*module.split("."))
        obj = (dest / base).with_suffix(".olean")
        if obj.exists():
            continue
        obj.parent.mkdir(parents=True, exist_ok=True)
        p = subprocess.run(["lean", "-j1", "-E", "hasSorry", "-o", str(obj), str(base.with_suffix(".lean"))],
                           text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, env=env)
        lines = p.stdout.splitlines()
        for i, line in enumerate(lines):
            if " warning:" in line or " error:" in line:
                print("\n".join(lines[i:i + (2 if ' warning:' in line else 9)]), flush=True)
