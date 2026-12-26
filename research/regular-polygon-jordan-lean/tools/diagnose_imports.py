"""Show downstream errors after a failed strict build, using no saved outputs.

Run via lake env with the topological order from replay_checkpoint.py
--list-only. The scratch file orders the unbuilt sources and hoists the
available imports so the elaborator can also inspect later statements.
Positions are mapped back to originals. This is solely diagnostic. No
object file is created or imported by the authoritative Lake check.
"""
from pathlib import Path
from bisect import bisect_right
import json
import re
import subprocess
import sys
import tempfile

modules = [s.split()[0] for s in Path(sys.argv[1]).read_text().splitlines()[1:]]
missing = {}
imports = {}
for module in modules:
    base = Path(*module.split("."))
    if (Path(".lake/build/lib/lean") / base).with_suffix(".olean").exists():
        continue
    if module.startswith(("PortedPolygonal.", "PolygonDissection.")):
        sys.exit("Resolve the vendor build first.")
    contents = base.with_suffix(".lean").read_text()
    missing[module] = contents
    for name in re.findall(r"^import +([\w.]+)", contents, re.M):
        imports[name] = True
if not missing:
    sys.exit(0)

lines = ["import " + name for name in imports if name not in missing]
starts = []
names = []
for module, src in missing.items():
    starts.append(len(lines)+1)
    names.append(module)
    body = re.sub(r"^import [^\n]*", "", src, flags=re.M)
    lines.extend(body.splitlines())
    scopes = re.findall(r"^(?:noncomputable section|section|namespace|end)\b", body, re.M)
    lines.extend(["end"] * sum(1 if s != "end" else -1 for s in scopes))
print("DIAGNOSTICS ONLY; original module checks required:", len(names), flush=True)
with tempfile.TemporaryDirectory() as tmp:
    probe = Path(tmp) / "Inspect.lean"
    probe.write_text("\n".join(lines)+"\n")
    result = subprocess.run(["lean", "-j1", "--json", "-DmaxErrors=400", "-R", tmp, str(probe)],
                            stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
for line in result.stdout.splitlines():
    try:
        msg = json.loads(line)
    except ValueError:
        print(line[:200])
        continue
    if msg.get("severity") not in ("warning", "error"):
        continue
    pos = msg["pos"]
    idx = bisect_right(starts, pos["line"])-1
    name = names[idx] if idx >= 0 else "imports"
    lineno = pos["line"]-starts[idx]+1 if idx >= 0 else pos["line"]
    detail = msg["data"]
    if "declaration uses" in detail:
        continue
    if msg["severity"] == "warning":
        detail = detail.split("\n\n")[0]
    print(f"probe {name}:{lineno}:{pos['column']} {msg['severity']}: {detail[:780]}")
