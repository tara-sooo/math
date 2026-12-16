#!/usr/bin/env python3
"""Independent arithmetic census and terminal-cover audit for the proper lane."""
import argparse
import hashlib
from math import isqrt
import json
from pathlib import Path

def kmax(n):return isqrt(isqrt((n*n-1)//12))
def norm(j,y):return j*j+3*y*y

def groups(lo,hi,vertex=False,signed=True):
    if vertex:
        for j in range(lo+(lo%2),hi+1,2):yield j,0
    else:
        for j in range(1,isqrt(hi)+1):
            for y in range(1 if j%2 else 2,(j-1)//3+1,2):
                n=norm(j,y)
                if n>hi:break
                if n>=lo:
                    yield j,y
                    if signed:yield j,-y

def manifest(f,lo,hi,vertex):
    data=[json.loads(line) for line in f.read_text().splitlines()]
    assert data and data[-1]["lo"]==lo and data[-1]["hi"]==hi and data[-1]["vertex"]==vertex
    meta=data.pop()
    assert len(data)==meta["rows"]
    expected=set(groups(lo,hi,vertex,False))
    assert len(data)==len(expected) and {(x["j"],x["y"]) for x in data}==expected
    total=0;kept=set()
    for row in data:
        j,y=row["j"],row["y"]
        n=norm(j,y)
        assert row["D"]==n
        tm=kmax(n); total+=tm
        for k,boxes,floor,remain in row["survivors"]:
            assert 1<=k<=tm and (j,y,k) not in kept and (floor>0 or remain>0)
            kept.add((j,y,k))
    assert meta["cases"]==total and meta["fail"]==len(kept)
    assert meta["eliminated"]+len(kept)==total
    return kept if vertex else kept|{(j,-y,k) for j,y,k in kept}

def audit(f,lo,hi,vertex=False,filtered=None):
    if filtered is not None:
        intended=manifest(filtered,lo,hi,vertex)
    else:
        intended={(j,y,k) for j,y in groups(lo,hi,vertex)
                  for k in range(1,kmax(norm(j,y))+1)}
    rows={}; seen_groups={}; attempts=0; header=None
    for line in f.read_text().splitlines():
        p=line.split()
        if p[0]=="GROUP":
            assert p[4:]==["unresolved"],line
            key=tuple(map(int,p[1:3]));assert key not in seen_groups
            seen_groups[key]=int(p[3]);continue
        if p[0].isalpha() or p[0] in ("GROUP_COUNT","NORM_RANGE"):
            assert header is None
            header=line;continue
        z=tuple(map(int,p));assert len(z)==8 and z[:3] in intended
        rows[z[:3]]=z;attempts+=1
    assert set(rows)==intended
    goal_counts={}
    for j,y,k in intended:goal_counts[j,y]=goal_counts.get((j,y),0)+1
    assert seen_groups==goal_counts
    assert all(row[6]==row[7]==0 and row[4]==2*row[5]-1 for row in rows.values())
    ordered=sorted(rows.values())
    data="".join(" ".join(map(str,r))+"\n" for r in ordered).encode()
    return dict(lo=lo,hi=hi,vertex=vertex,filtered=filtered is not None,
        groups=len(seen_groups),terminal_entries=len(ordered),raw_attempts=attempts,
        nodes=sum(r[4] for r in ordered),rejects=sum(r[5] for r in ordered),
        unresolved=0,canonical_sha256=hashlib.sha256(data).hexdigest())

if __name__=="__main__":
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("log",type=Path);p.add_argument("lower",type=int);p.add_argument("upper",type=int)
    p.add_argument("--manifest",type=Path);p.add_argument("--vertex",action="store_true")
    a=p.parse_args()
    print(json.dumps(audit(a.log,a.lower,a.upper,a.vertex,a.manifest),sort_keys=True))
