"""Verify the exact seven role snapshots, with a reversible extraction of Beta's generic arc proofs."""
import json, pathlib, subprocess

root = pathlib.Path(__file__).resolve().parents[1]
repo = root.parents[2]
manifest = json.loads((root / "docs/V6-INTEGRATION.json").read_text())
beta_path = "research/dudeney-curved/formalization/CurvedDudeney/Beta/EnumerationFree.lean"
def git_blob(data):
    return subprocess.check_output(["git", "hash-object", "--stdin"], input=data).decode().strip()

for role in manifest["roles"]:
    for record in role["files"]:
        path = record["path"]
        if path == beta_path:
            continue
        actual = git_blob((repo / path).read_bytes())
        if actual != record["sha"]:
            raise SystemExit(f"{path}: {actual} != {record['sha']}")

beta = (root / "CurvedDudeney/Beta/EnumerationFree.lean").read_text()
packing = (root / "CurvedDudeney/ArcPacking.lean").read_text()
def doc_start(source, theorem):
    return source.rindex("/--", 0, source.index("theorem " + theorem + " "))
a = doc_start(packing, "arc_eq_of_contained_endpoints")
b = doc_start(packing, "increasing_arc_isometry_fixed_independent")
end = packing.rindex("\nend CurvedDudeney.Beta\n")
first = packing[a:b]
second = packing[b:end]
i = doc_start(beta, "straightGerm_of_straight_carrier")
j = doc_start(beta, "ordinary_whole_arc")
original = (beta[:i].replace("import CurvedDudeney.ArcPacking", "import CurvedDudeney.Beta.RoundTwoFinite", 1)
            + first + beta[i:j] + second + beta[j:])
expected = next(r["sha"] for role in manifest["roles"] for r in role["files"] if r["path"] == beta_path)
if git_blob(original.encode()) != expected:
    raise SystemExit("Beta source extraction was not lossless")
print("V6_ROLE_SNAPSHOTS_OK")
