#!/usr/bin/env python3
"""Symmetric vertex-up center-mask replay at even m=42,...,72."""
from concurrent.futures import ProcessPoolExecutor
from math import isqrt
from pathlib import Path
import subprocess
import sys
import tempfile
base=Path(__file__).resolve().parent.parent
sys.path.insert(0,str(base/"round-25"))
from cover_small_period_shapes import group
if __name__=="__main__":
    with tempfile.TemporaryDirectory(prefix="dudeney_vertex_up_") as t:
        b=Path(t)/"checker"
        subprocess.run(["g++","-std=c++17","-O3",str(base/"round-24/center_cover_checker.cpp"),
                        "-o",str(b)],check=True)
        with ProcessPoolExecutor(max_workers=4) as ex:
            checked=[]
            for m,y,rows in ex.map(group,((str(b),m,0) for m in range(42,73,2))):
                assert y==0 and len(rows)==isqrt(isqrt((m**4-1)//12))
                for rr in rows:
                    for row in rr: print(*row)
                    checked.append(rr[-1])
        kept=[r for r in checked if r[-2:]!=(0,0)]
        excluded=[r for r in checked if r[-2:]==(0,0)]
        assert len(checked)==482 and len(excluded)==481
        assert sum(r[4] for r in excluded)==118147 and sum(r[5] for r in excluded)==59314
        assert [r[:3] for r in kept]==[(58,0,27)]
        print("Remaining (recheck by the inherited Round 11 physical checker):",kept)
