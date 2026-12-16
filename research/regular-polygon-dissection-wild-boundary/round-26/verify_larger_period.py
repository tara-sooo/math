#!/usr/bin/env python3
"""Reproduce the d >= 3/40 extension with inherited exact C++ checkers."""
from concurrent.futures import ProcessPoolExecutor, ThreadPoolExecutor
import csv
import io
from math import isqrt
from pathlib import Path
import re
import subprocess
import sys
import tempfile

HERE=Path(__file__).resolve().parent
BASE=HERE.parent
sys.path.insert(0,str(BASE/"round-25"))
from cover_small_period_shapes import group

RESIDUALS=((11,3,1),(12,2,1),(12,2,2),(13,1,2),(13,1,3),(13,3,1),(14,2,2),
           (14,4,1),(15,3,1),(15,3,2),(16,4,1),(17,3,2),(19,5,1))

def build(src,out):
    subprocess.run(["g++","-std=c++17","-O3",str(src),"-o",str(out)],check=True)

def field(s,k):
    return int(re.search(r"\b"+k+r"=(\d+)\b",s).group(1))

def main():
    with tempfile.TemporaryDirectory(prefix="dudeney_larger_period_") as temp:
        root=Path(temp)
        center=root/"center"; build(BASE/"round-24/center_cover_checker.cpp",center)
        flux=root/"flux"; build(BASE/"round-11/flux_shift.cpp",flux)
        fiber=root/"fiber"; build(BASE/"round-11/fiber_refine.cpp",fiber)
        vf=[]
        with ProcessPoolExecutor(max_workers=4) as pool:
            for m,y,rows in pool.map(group,((str(center),m,0) for m in range(14,41,2))):
                assert y==0 and len(rows)==isqrt(isqrt((m**4-1)//12))
                vf.extend(xs[-1] for xs in rows)
                for xs in rows:
                    for x in xs: print("VERT",*x)
        assert len(vf)==196 and sum(x[4] for x in vf)==116532
        assert sum(x[5] for x in vf)==58364 and all(x[-2:]==(0,0) for x in vf)
        print("VERTEX_CERTIFIED",len(vf),116532,58364,flush=True)
        original=root/"input.csv"; centers=root/"centers.csv"
        with original.open("w") as f:
            w=csv.writer(f,lineterminator="\n")
            w.writerow(("family","P","Q","J","Y","k"))
            for j,y,k in RESIDUALS:
                w.writerow((2,9,j*j+3*y*y,j,y,k))
        result=subprocess.run([str(flux),str(original),"64","16","shift"],
                              capture_output=True,text=True,check=True)
        print(result.stderr,end="",flush=True)
        centers.write_text(result.stdout)
        groups=sorted({tuple(int(row[k]) for k in ("P","Q","k"))
                       for row in csv.DictReader(io.StringIO(result.stdout))})
        assert len(groups)==13 and field(result.stderr.splitlines()[-1],"leaves")==17319
        def solve(case):
            p,q,k=case
            r=subprocess.run([str(fiber),str(centers),str(p),str(q),str(k),"64","400000","16"],
                             capture_output=True,text=True,check=True)
            assert len(r.stdout.splitlines())==1
            assert field(r.stderr,"leaves")==0 and field(r.stderr,"limited")==0
            print(r.stderr.strip(),flush=True)
            return field(r.stderr,"input"),field(r.stderr,"boxes")
        with ThreadPoolExecutor(max_workers=4) as pool:
            sums=list(pool.map(solve,groups))
        assert sum(u for u,v in sums)==17319 and sum(v for u,v in sums)==37909
        print("GENERIC_RESIDUALS_CERTIFIED",len(groups),17319,37909)
if __name__=="__main__":main()
