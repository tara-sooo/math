#!/usr/bin/env python3
"""Read the unchanged R8 integer counter and add the proved later filters."""
import sys
from pathlib import Path

HERE=Path(__file__).resolve().parent
BASE=HERE.parent
counter=BASE/"round-08/count_final.py"
src=counter.read_text()
assert src.count("(3*a)%b==0")==1 and src.count("if not arith:continue")==1
src=src.replace("(3*a)%b==0","(3*a)%(2*b)==0")
src=src.replace("if not arith:continue",'if not arith or fam=="hex-side-horizontal" or P*24**2>=Q:continue')
sys.argv=[str(p) for p in [counter,BASE/"round-06/vertical_candidates.csv",*(
    BASE/x for x in (
        "round-07/hex_filter.csv","round-07/hex_support_500.csv","round-07/hex_support_1000.csv",
        "round-08/refine_200.csv","round-08/refine_500.csv","round-08/refine_1000.csv","round-08/refine_1500.csv")
    ),HERE/"small_gap_mask512.csv",HERE/"small_gap_mask768.csv"]]
exec(compile(src,str(counter),"exec"),{"__name__":"__main__"})
