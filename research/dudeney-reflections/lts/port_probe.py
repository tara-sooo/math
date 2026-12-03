"""Inspect and compile the exact v1.0.0 lower-bound import closure under the
current validation environment. No source edits or kernel shortcuts.
Run using lake env python3 port_probe.py EXTERNAL_SOURCE OUTPUT_DIR.
The external sources are Apache-2.0:
https://github.com/kanicoro0/triangle-square-dissection/tree/32094203b7074c781eac1f485156bd4259f18b98
"""
from pathlib import Path
import os
import re
import subprocess
import sys
import json
import time

root = Path(sys.argv[1]).resolve()
out = Path(sys.argv[2]).resolve()
out.mkdir(parents=True, exist_ok=True)
target = "PolygonDissection.InteriorConnectedTheorem"
order, visited, active = [], set(), set()
sources = {}

# Erase nested block comments and line comments while retaining line offsets.
# Preserve string literals for the checker-incompatibility inventory.
def uncomment(s):
    acc = []
    i, depth, quoted = 0, 0, False
    while i < len(s):
        if depth:
            if s.startswith("/-", i):
                depth += 1; acc.extend("  "); i += 2
            elif s.startswith("-/", i):
                depth -= 1; acc.extend("  "); i += 2
            else:
                acc.append("\n" if s[i] == "\n" else " "); i += 1
        elif quoted:
            acc.append(s[i])
            if s[i] == "\\" and i + 1 < len(s):
                i += 1; acc.append(s[i])
            elif s[i] == '"':
                quoted = False
            i += 1
        elif s.startswith("/-", i):
            depth = 1; acc.extend("  "); i += 2
        elif s.startswith("--", i):
            j = s.find("\n", i)
            if j < 0:
                j = len(s)
            acc.extend(" " * (j-i)); i = j
        else:
            if s[i] == '"':
                quoted = True
            acc.append(s[i]); i += 1
    if depth:
        raise ValueError("Unclosed block comment")
    return "".join(acc)

def visit(module):
    if module in visited:
        return
    if module in active:
        raise ValueError(f"Import cycle: {module}")
    active.add(module)
    p = root.joinpath(*module.split(".")).with_suffix(".lean")
    s = p.read_text(encoding="utf-8")
    src = uncomment(s)
    sources[module] = (p, src)
    for match in re.finditer(r"(?m)^\s*(?:(?:public|private)\s+)?import\s+([^\n]+)", src):
        for dep in match.group(1).split():
            if dep.startswith("PolygonDissection"):
                visit(dep)
    active.remove(module)
    visited.add(module)
    order.append(module)

visit(target)
inventory = {
    "target": target,
    "modules": len(order),
    "bytes": sum(sources[m][0].stat().st_size for m in order),
    "order": order,
}
# Inventory only, not a replacement for the official LtS checker.
patterns = {
    "hash_command": r"(?m)^\s*#\w+",
    "forbidden_token": r"\b(?:native_decide|sorry|admit|axiom|unsafe|partial|implemented_by|extern|macro|syntax|elab|notation|initialize|run_cmd|simproc|sorryAx|attribute|opaque|dbgTrace|reduceBool|reduceNat)\b",
    "double_quote": '"',
    "option": r"(?m)^\s*set_option\s+[^\n]+",
}
for label, pattern in patterns.items():
    matches = []
    for m in order:
        p, s = sources[m]
        for hit in re.finditer(pattern, s):
            matches.append([m, s.count("\n", 0, hit.start())+1, hit.group().strip()[:180]])
    inventory[label] = {"count": len(matches), "examples": matches[:100]}

(out / "inventory.json").write_text(json.dumps(inventory, indent=2, ensure_ascii=False))
print(json.dumps({k: v for k,v in inventory.items() if k != "order"}, ensure_ascii=False), flush=True)

env = os.environ.copy()
env["LEAN_PATH"] = str(out) + os.pathsep + env.get("LEAN_PATH", "")
env["LEAN_NUM_THREADS"] = "1"
started = time.monotonic()
for i,m in enumerate(order,1):
    p = sources[m][0]
    dst = out.joinpath(*m.split(".")).with_suffix(".olean")
    dst.parent.mkdir(parents=True, exist_ok=True)
    remaining = 20*60 - (time.monotonic()-started)
    if remaining <= 0:
        print(f"Budget reached: {i-1}/{len(order)} modules checked", flush=True)
        sys.exit(2)
    print(f"[{i}/{len(order)}] {m}", flush=True)
    try:
        run = subprocess.run(["lean", "-o", str(dst), str(p.relative_to(root))],
                             cwd=root, env=env, timeout=remaining,
                             text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    except subprocess.TimeoutExpired as err:
        print(err, flush=True)
        sys.exit(2)
    if run.stdout:
        print(run.stdout, flush=True)
    if run.returncode:
        print(f"First port failure: {m}", flush=True)
        sys.exit(run.returncode)
print(f"All {len(order)} modules checked.", flush=True)
probe = out / "Audit.lean"
probe.write_text("import PolygonDissection.InteriorConnectedTheorem\n"
                 "#print axioms PolygonDissection.InteriorConnectedTheorem.equalArea\n")
p = subprocess.run(["lean", str(probe)], cwd=out, env=env,
                   text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
print(p.stdout, flush=True)
if p.returncode:
    sys.exit(p.returncode)
match = re.search(r"depends on axioms:\s*\[([^\]]*)\]", p.stdout)
allowed = {"propext", "Classical.choice", "Quot.sound"}
if not match or set(x.strip() for x in match.group(1).split(",")) - allowed:
    raise SystemExit("Unexpected or missing axiom audit")
