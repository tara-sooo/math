"""Run after lake build of all 13 bundles, from the project root under lake env."""
import hashlib
import json
from pathlib import Path
import re
import subprocess
import tempfile

vendor = Path("vendor/regular-polygon-dissection")
manifest = json.loads((vendor / "accepted-manifest.json").read_text())
for row in manifest["accepted_modules"]:
    path = Path(*row["module"].split(".")).with_suffix(".lean")
    if hashlib.sha256(path.read_bytes()).hexdigest() != row["sha256"]:
        raise SystemExit(f"Unexpected source for {path}")
prefix = "PolygonDissection.Research.RowGraph."
checks = list(dict.fromkeys(manifest["verified_declarations"] + [
    prefix + "RegularHull.no_three",
    prefix + "RegularHull.no_three_interior",
    prefix + "RegularHull.no_three_of_preconnected",
    prefix + "regular_polygon_four_of_preconnected",
]))
imports = list(dict.fromkeys(manifest["audit_imports"] + ["PortedPolygonal.Chunk012"]))
with tempfile.TemporaryDirectory() as workspace:
    audit = Path(workspace) / "PolygonalAudit.lean"
    audit.write_text("".join(f"import {m}\n" for m in imports) +
                     "".join(f"#print axioms {n}\n" for n in checks))
    result = subprocess.run(["lean", "-E", "hasSorry", "-R", workspace, str(audit)],
                            text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
print(result.stdout, end="")
result.check_returncode()
for n in checks:
    if f"'{n}' does not depend on any axioms" in result.stdout:
        continue
    m = re.search("'" + re.escape(n) + r"' depends on axioms:\s*\[([^\]]*)\]", result.stdout)
    if not m or set(map(str.strip, m[1].split(","))) - {"propext", "Classical.choice", "Quot.sound"}:
        raise SystemExit(f"Unexpected or missing axiom report for {n}")
print("POLYGONAL_E_AXIOMS_OK", len(checks))
