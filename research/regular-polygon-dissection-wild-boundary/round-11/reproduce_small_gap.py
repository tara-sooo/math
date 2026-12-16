#!/usr/bin/env python3
"""Replay the certified small-period angular masks. Unresolved cells are kept.
The archived 512 anchor pass inherited the first 1258 rows of the base scan.
The prefix is a work-scheduling choice, not a constraint on viable geometry.
"""
import argparse
from concurrent.futures import ThreadPoolExecutor
import csv
from pathlib import Path
import subprocess
import sys

HERE=Path(__file__).resolve().parent
BASE=HERE.parent
COLUMNS=("den","bin_scale","hex_bin","square_bin","status","tested")
GRID={(i,j) for i in range(32) for j in range(48)}

def read(path):
    with path.open() as f:
        r=csv.DictReader(f)
        assert tuple(r.fieldnames)==COLUMNS
        return list(r)

def key(row):
    return int(row["hex_bin"]),int(row["square_bin"])

def write(path, rows):
    with path.open("w") as f:
        w=csv.DictWriter(f,fieldnames=COLUMNS,lineterminator="\n")
        w.writeheader()
        w.writerows(sorted(rows,key=key))

def merge(a,b):
    c={key(r):r for r in a}
    for r in b:
        k=key(r)
        if c[k]["status"]=="retained" and r["status"]=="excluded":
            c[k]=r
    assert c.keys()==GRID
    return list(c.values())

def compare(a,b):
    aa,bb=read(a),read(b)
    assert aa==bb, (a,b)

def run(args,out,err,seconds=360):
    with out.open("w") as f,err.open("w") as g:
        subprocess.run([str(x) for x in args],stdout=f,stderr=g,check=True,timeout=seconds)

def main(out,jobs):
    if out.exists() and (not out.is_dir() or any(out.iterdir())):
        raise ValueError("use a new empty output directory")
    out.mkdir(parents=True,exist_ok=True)
    exe=out/"small_gap"
    run(["g++","-O3","-std=c++17",HERE/"small_gap.cpp","-o",exe],out/"build.out",out/"build.log")
    old=BASE/"round-08/refine_500.csv"
    b=out/"small_gap_mask512_base.csv"
    run([exe,512,20000,old,"base"],b,out/"base.log")
    compare(b,HERE/b.name)
    inherited=out/"inherited.csv"
    write(inherited,merge(read(old),read(b)[:1258]))

    def parallel(den,cap,mask):
        def stripe(lo):
            dst=out/f"stripe-{den}-{lo}.csv"
            run([exe,den,cap,mask,lo,lo+8],dst,out/f"stripe-{den}-{lo}.log")
            rows=read(dst)
            assert len(rows)==384 and {key(r) for r in rows}=={(i,j) for i in range(lo,lo+8) for j in range(48)}
            return rows
        with ThreadPoolExecutor(max_workers=jobs) as pool:
            return [row for rows in pool.map(stripe,range(0,32,8)) for row in rows]

    u=out/"small_gap_mask512.csv"
    write(u,merge(read(b),parallel(512,30000,inherited)))
    compare(u,HERE/u.name)
    v=out/"small_gap_mask768.csv"
    write(v,parallel(768,25000,u))
    compare(v,HERE/v.name)
    masks=[BASE/x for x in (
        "round-07/hex_filter.csv",
        "round-07/hex_support_500.csv",
        "round-07/hex_support_1000.csv",
        "round-08/refine_200.csv",
        "round-08/refine_500.csv",
        "round-08/refine_1000.csv",
        "round-08/refine_1500.csv",
    )]
    count=out/"small_gap_counts.txt"
    run([sys.executable,BASE/"round-08/count_final.py",BASE/"round-06/vertical_candidates.csv",*masks,u,v],
        count,out/"count.log")
    assert count.read_bytes()==(HERE/count.name).read_bytes()
    print(count.read_text(),end="")
    print("mask replay matches archived data; retained angular bins are not witnesses")

if __name__=="__main__":
    ap=argparse.ArgumentParser()
    ap.add_argument("out",type=Path)
    ap.add_argument("--jobs",type=int,default=4,choices=range(1,5))
    a=ap.parse_args()
    main(a.out.resolve(),a.jobs)
