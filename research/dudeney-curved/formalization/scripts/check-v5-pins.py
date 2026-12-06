import pathlib, subprocess
root = pathlib.Path(__file__).resolve().parents[1]
expected = {
    "CurvedDudeney/Statement.lean": "43f51a3a015e46725f7eb3f82d172f9cec7facf8",
    "lean-toolchain": "0ec5999cc044e45c8e7c613fc6830e018b47d595",
    "lakefile.toml": "c9c274ecfeea0843d819c7cf8857894704564739",
    "lake-manifest.json": "a46a722e2ff2cda16c11a8151e9997cda73fd782",
    "CurvedDudeney/Finite.lean": "34828228532aaa1030f90efff8e4a23be7bdb627",
    "CurvedDudeney/FiniteGeometry.lean": "acdc8c21f3bcb762a8a3ed6befd93cd068611bf1",
    "CurvedDudeney/ModelUniverse.lean": "e43f6af4eda767c5a21e59a4b4a8b34254e28d5b",
    "CurvedDudeney/SharedChecker.lean": "41b303740a09886f3f3f9e81fc2bbf3508435124",
}
for path, sha in expected.items():
    actual = subprocess.check_output(["git", "hash-object", str(root/path)], text=True).strip()
    if actual != sha:
        raise SystemExit(f"{path}: {actual} != {sha}")
print("V5_PINNED_INPUTS_OK")
