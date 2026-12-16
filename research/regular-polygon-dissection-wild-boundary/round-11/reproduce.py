#!/usr/bin/env python3
"""Reproduce R11 d>=1/4 proof computations from the untouched R6/R8 artifacts.
Provide a fresh empty output directory outside the checkout. Uses Python 3/GCC.
"""
import argparse
from concurrent.futures import ThreadPoolExecutor
import csv
from pathlib import Path
import re
import subprocess
import sys

HERE = Path(__file__).resolve().parent
BASE = HERE.parent

def run(cmd, out, err, seconds=180):
    with out.open("w") as output, err.open("w") as log:
        subprocess.run([str(arg) for arg in cmd], stdout=output, stderr=log,
                       check=True, timeout=seconds)
    lines = err.read_text().splitlines()
    return lines[-1] if lines else ""

def rows(path):
    payload = path.read_text().splitlines()[1:]
    assert len(set(payload)) == len(payload)
    return set(payload)

def result(line, name):
    match = re.search(r"\b" + name + r"=(\d+)(?:\s|$)", line)
    assert match, (line, name)
    return int(match[1])

def main(out, jobs):
    if out.exists() and (not out.is_dir() or any(out.iterdir())):
        raise ValueError("output must be an empty directory")
    out.mkdir(parents=True, exist_ok=True)
    base = BASE / "round-08"
    combined = []

    original = base / "large2.csv"
    run([sys.executable, base / "large_candidates.py", 2, BASE / "round-06/vertical_candidates.csv"],
        out / "large2-regenerated.csv", out / "large2-regenerated.log")
    assert (out / "large2-regenerated.csv").read_bytes() == original.read_bytes()
    run([sys.executable, HERE / "vertex_up_parity.py", BASE],
        out / "vertex-up-parity.txt", out / "vertex-up-parity.err")
    combined.extend((out / "vertex-up-parity.txt").read_text().splitlines())

    for src, ex in [(base / "level_cover.cpp", "legacy"), (HERE / "flux_shift.cpp", "flux_shift"),
                    (HERE / "fiber_refine.cpp", "fiber_refine")]:
        run(["g++", "-O3", "-std=c++17", src, "-o", out / ex],
            out / (ex + "-build.out"), out / (ex + "-build.err"))
    legacy = run([out / "legacy", original, 16], out / "legacy16.csv", out / "legacy16.log")
    combined.append(legacy)
    assert result(legacy, "survivor_boxes") == 4684

    def calc(res, phases, mode):
        name = f"{res}-{phases}-{mode}"
        csv_path, log = out / (name + ".csv"), out / (name + ".log")
        summary = run([out / "flux_shift", original, res, phases, mode], csv_path, log)
        combined.append(summary)
        assert result(summary, "candidates") == 11 and result(summary, "geoms") == 11
        return csv_path

    old16 = calc(16, 4, "base")
    new16 = calc(16, 4, "shift")
    old64 = calc(64, 4, "base")
    new64 = calc(64, 4, "shift")
    fine = calc(64, 16, "shift")
    assert {row for row in rows(out/"legacy16.csv") if not row.startswith("1,")} == rows(old16)
    assert rows(new16) < rows(old16) and (len(rows(new16)),len(rows(old16))) == (3608,3633)
    assert rows(new64) < rows(old64) and (len(rows(new64)),len(rows(old64))) == (22288,22481)
    assert rows(fine) < rows(new64) and len(rows(fine)) == 22128

    geometries = []
    horizontal = odd = 0
    with original.open() as f:
        for row in csv.DictReader(f):
            fam, p, q, j, y, k = (int(row[i]) for i in ("family","P","Q","J","Y","k"))
            if fam == 1:
                horizontal += 1
                continue
            if fam == 0:
                assert (3*j)%y == 0
                if (3*j//y)%2:
                    odd += 1
                    continue
            geometries.append((p,q,k))
    assert (horizontal,odd,len(geometries)) == (3,3,8)

    def fiber(g):
        p,q,k = g
        name = f"fiber-{p}-{q}-{k}"
        initial = out / (name + ".csv")
        ln = run([out / "fiber_refine", fine, p,q,k,64,175000], initial, out / (name + ".log"))
        assert len(rows(initial)) == result(ln,"leaves") + result(ln,"limited")
        assert result(ln,"leaves") == 0 and result(ln,"input") > 0
        rec = [ln]
        if result(ln,"limited"):
            assert g == (9,28,2) and result(ln,"limited") == 1140
            residue = out / (name + "-resume.csv")
            resumed = run([out / "fiber_refine", initial, p,q,k,64,250000], residue,
                          out / (name + "-resume.log"))
            assert result(resumed,"input") == 1140
            assert not rows(residue)
            assert result(resumed,"leaves") == 0 and result(resumed,"limited") == 0
            rec.append(resumed)
        return rec

    with ThreadPoolExecutor(max_workers=jobs) as pool:
        for entries in pool.map(fiber, geometries):
            combined.extend(entries)
    combined.append("d>=1/2: horizontal 3 (R10); odd vertex-up 3 (§1); physical 8 (no surviving leaves or budget remainder).")
    medium_all = out / "large3-regenerated.csv"
    run([sys.executable, base / "large_candidates.py", 3, BASE / "round-06/vertical_candidates.csv"],
        medium_all, out / "large3-regenerated.log")
    medium_input = out / "large3-new.csv"
    expected = {"total":39, "horizontal":10, "odd":10}
    observed = dict.fromkeys(expected, 0)
    middle = []
    with medium_all.open() as f:
        for row in csv.DictReader(f):
            observed["total"] += 1
            fam,p,q,j,y = (int(row[k]) for k in ("family","P","Q","J","Y"))
            if fam == 1:
                observed["horizontal"] += 1
                continue
            if fam == 0:
                assert (3*j)%y == 0
                if (3*j//y)%2:
                    observed["odd"] += 1
                    continue
            if 4*p < q:
                middle.append(row)
    assert observed == expected and len(middle) == 11
    with medium_input.open("w") as f:
        w=csv.DictWriter(f,fieldnames=list(middle[0]),lineterminator="\n")
        w.writeheader()
        w.writerows(middle)
    medium_fine = out / "large3-64-16-shift.csv"
    ln=run([out/"flux_shift",medium_input,64,16,"shift"],medium_fine,out/"large3-64-16-shift.log")
    combined.append(ln)
    assert result(ln,"candidates")==11 and result(ln,"geoms")==10
    with medium_fine.open() as f:
        actual = list(dict.fromkeys((int(r["P"]),int(r["Q"]),int(r["k"])) for r in csv.DictReader(f)))
    assert len(actual)==10 and len(rows(medium_fine))==12360
    assert {(int(r["P"]),int(r["Q"]),int(r["k"])) for r in middle} - set(actual) == {(9,64,3)}

    def medium_fiber(g):
        p,q,k=g
        name=f"medium-{p}-{q}-{k}"
        s=out/(name+".csv")
        ln=run([out/"fiber_refine",medium_fine,p,q,k,64,150000],s,out/(name+".log"))
        assert result(ln,"input")>0 and not rows(s)
        assert result(ln,"leaves")==0 and result(ln,"limited")==0
        return ln

    with ThreadPoolExecutor(max_workers=jobs) as pool:
        combined.extend(pool.map(medium_fiber, actual))
    combined.append("d>=1/3: horizontal 10 (R10); odd vertex-up 10 (§1); shift+point only 1; physical 18 (no residual).")
    quarter_all = out / "large4-regenerated.csv"
    run([sys.executable, base / "large_candidates.py", 4, BASE / "round-06/vertical_candidates.csv"],
        quarter_all, out / "large4-regenerated.log")
    quarter_input = out / "large4-new.csv"
    expected = {"total":74, "horizontal":15, "odd":15}
    observed = dict.fromkeys(expected, 0)
    quarter = []
    with quarter_all.open() as f:
        for row in csv.DictReader(f):
            observed["total"] += 1
            fam,p,q,j,y = (int(row[k]) for k in ("family","P","Q","J","Y"))
            if fam == 1:
                observed["horizontal"] += 1
                continue
            if fam == 0:
                assert (3*j)%y == 0
                if (3*j//y)%2:
                    observed["odd"] += 1
                    continue
            if 9*p < q:
                quarter.append(row)
    assert observed == expected and len(quarter) == 25
    with quarter_input.open("w") as f:
        w=csv.DictWriter(f,fieldnames=list(quarter[0]),lineterminator="\n")
        w.writeheader()
        w.writerows(quarter)
    quarter_fine = out / "large4-64-16-shift.csv"
    ln=run([out/"flux_shift",quarter_input,64,16,"shift"],quarter_fine,out/"large4-64-16-shift.log")
    combined.append(ln)
    assert result(ln,"candidates")==25 and result(ln,"geoms")==18
    with quarter_fine.open() as f:
        actual = list(dict.fromkeys((int(r["P"]),int(r["Q"]),int(r["k"])) for r in csv.DictReader(f)))
    assert len(actual)==18 and len(rows(quarter_fine))==15869

    def quarter_fiber(g):
        p,q,k=g
        name=f"quarter-{p}-{q}-{k}"
        s=out/(name+".csv")
        ln=run([out/"fiber_refine",quarter_fine,p,q,k,64,160000],s,out/(name+".log"))
        assert result(ln,"input")>0 and result(ln,"limited")==0
        if g==(9,84,4):
            assert len(rows(s))==42 and result(ln,"leaves")==42
            refined=out/(name+"-refine.csv")
            l2=run([out/"fiber_refine",s,p,q,k,256,300000,32],refined,out/(name+"-refine.log"))
            assert result(l2,"input")==42 and not rows(refined)
            assert result(l2,"leaves")==0 and result(l2,"limited")==0
            return [ln,l2]
        assert not rows(s) and result(ln,"leaves")==0
        return [ln]

    with ThreadPoolExecutor(max_workers=jobs) as pool:
        for entries in pool.map(quarter_fiber,actual):
            combined.extend(entries)
    combined.append("d>=1/4: horizontal 15 (R10); odd vertex-up 15 (§1); shift+point only 8; physical 36 (no residual).")
    verification = "\n".join(combined) + "\n"
    (out / "verification.txt").write_text(verification)
    print(verification, end="")

if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("output", type=Path)
    parser.add_argument("--jobs", type=int, default=4)
    args = parser.parse_args()
    assert 1 <= args.jobs <= 8
    main(args.output.resolve(), args.jobs)
