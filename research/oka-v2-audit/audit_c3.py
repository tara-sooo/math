#!/usr/bin/env python3
"""Independent finite-model audit of Oka report 28 v2, section 4.2.

No upstream code is executed. The pinned ZIP is read solely as data.
This is not a proof of the geometric entrance or of the main theorem.
"""
from fractions import Fraction as Q
from functools import lru_cache
from itertools import combinations
from collections import Counter
from pathlib import Path
import hashlib, io, json, sys, urllib.request, urllib.parse, zipfile

NAME = "第28報（第2版）：再計算用付属資料.zip"
URL = "https://zenodo.org/records/24826794/files/" + urllib.parse.quote(NAME) + "?download=1"
MD5 = "dfb4dad57bbad7f1853acb43873437ab"
ENTRY = "sources/results/support_general_coverage_c3_independent_upstream_20261204_1125.json"
PROFILES = [
("D1","D3",(1,4,5)),("D1","D4",(1,4,7)),
("D3","D13",(1,4,5)),("D3","D14",(1,4,7)),
("D3","E5",(0,3,5)),("D3","E6",(0,3,7)),("D3","E7",(2,3,7)),
("E1","D13",(1,4,5)),("E1","D14",(1,4,7)),
("E1","E5",(0,3,5)),("E1","E6",(0,3,7)),("E1","E7",(2,3,7))]
def pairings(xs):
    if not xs:
        yield ()
        return
    a,*tail=xs
    for b in tail:
        for m in pairings(tuple(x for x in tail if x!=b)):
            yield ((a,b),)+m

def sign(p,q):
    # exact sign of p + q * fourth_root(3)
    if not p: return (q>0)-(q<0)
    if not q or p*q>0: return (p>0)-(p<0)
    return ((p**4>3*q**4)-(p**4<3*q**4))*((p>0)-(p<0))

@lru_cache(None)
def metric(sides,m):
    # Rational RREF with two RHS columns, not the upstream propagation solver.
    mat=[]
    for s in range(7):
        mat.append([Q(int(sides[e]==s)+int(sides[f]==s)) for e,f in m]
                   +[Q(2 if s<3 else 0),Q(0 if s<3 else 1)])
    piv=[]; k=0
    for c in range(6):
        j=next((j for j in range(k,7) if mat[j][c]),None)
        if j is None: continue
        mat[k],mat[j]=mat[j],mat[k]
        v=mat[k][c];mat[k]=[x/v for x in mat[k]]
        for j in range(7):
            if j!=k and mat[j][c]:
                v=mat[j][c];mat[j]=[x-v*y for x,y in zip(mat[j],mat[k])]
        piv.append(c);k+=1
    if any(not any(r[:6]) and any(r[6:]) for r in mat):return 0
    free=set(range(6))-set(piv)
    for j,c in enumerate(piv):
        r=mat[j]
        if all(not r[f] for f in free) and sign(*r[6:])<=0:return 1
    return 2

def contours(m,b):
    # Use actual 24 flags, separate local J and matching B edges.
    par=list(range(24))
    def root(x):
        while par[x]!=x:
            x=par[x]
        return x
    def join(a,b):par[root(a)]=root(b)
    for e in range(12):
        nxt=(e+1)%6 if e<6 else 6+(e-5)%6
        join(2*e+1,2*nxt)
    for i,(e,f) in enumerate(m):
        bit=(b>>i)&1
        for j in (0,1):join(2*e+j,2*f+(j^bit))
    # Each site contributes its local J pair exactly once.
    parts={}
    for e in range(12):parts.setdefault(root(2*e),[]).append(e)
    return tuple(tuple(x) for x in parts.values())

def inventory(T,S,slots,roots):
    atoms=[];leaves=set()
    for i in range(12):
        t=i<6;v=i if t else slots[i-6];apex=v%2==0
        if t:d=1 if apex else 3 if T=="E1" and v==5 else 2
        else:d=(2 if v in roots else 1) if apex else (3 if S.startswith("E") and v==3 else 2)
        if d==1:leaves.add(i)
        omega=(2 if t else 3) if apex else 6
        atoms.append(((1 if t else -1)*(6*d-omega),int(d==1),int(d==3),int(t and apex),int(not t and apex),1))
    hidden=[]
    if T!="E1":hidden.append((6,0,1,0,0,0))
    if S.startswith("D"):hidden.append((-6,0,1,0,0,0))
    return atoms,hidden,leaves

def component_test(circles,verts,hidden):
    atoms=[tuple(sum(verts[i][j] for i in c) for j in range(5))+(1,) for c in circles]+hidden
    @lru_cache(None)
    def partition(indices):
        if not indices:return True
        a,*rest=indices
        for mask in range(1<<len(rest)):
            block=[a]+[x for i,x in enumerate(rest) if mask>>i&1]
            w,l,b,t,s,n=(sum(atoms[i][k] for i in block) for k in range(6))
            beta2=2+b-l
            if w==0 and t in (0,3) and s%2==0 and beta2>=0 and beta2%2==0 and 2*(n-1)<=beta2:
                if partition(tuple(x for i,x in enumerate(rest) if not(mask>>i&1))):return True
        return False
    return partition(tuple(range(len(atoms))))

def field_exclusion(m,b,dirs):
    rows=[]
    for i,(e,f) in enumerate(m):
        u,v=int(e>=6),int(f>=6)
        bit=(b>>i)&1;h=bit^1^u^v;sgn=1-2*h
        rows.append((-h,v-sgn*u,dirs[f]-sgn*dirs[e]+12*bit))
    rank=any(a*d-b*c for (a,b,_),(c,d,_) in combinations(rows,2))
    mixed=any(abs(r[1])==1 for r in rows)
    if not(rank and mixed):return False
    # TT with bit 1 has nonzero constant modulo 24.
    # Otherwise TT forces x in {0,8,16}, a mixed row y integral mod 24.
    assert any(e<6 and f<6 for e,f in m)
    return not any(all((a*x+b*y+c)%24==0 for a,b,c in rows)
                   for x in (0,8,16) for y in range(24))

def audit(raw):
    assert hashlib.md5(raw).hexdigest()==MD5,"unexpected archive bytes"
    with zipfile.ZipFile(io.BytesIO(raw)) as z:
        archived=json.loads(z.read(ENTRY))
    old={r["profile"]:r for r in archived["rows"]}
    ms=list(pairings(tuple(range(12))))
    assert len(ms)==10395
    # Cache contour work over profiles with identical boundary side patterns.
    all_results=[]
    for T,S,roots in PROFILES:
        name=T+"x"+S
        slots=tuple(sorted(set((0,2,4,6)+roots)))
        sides=(0,0,1,1,2,2)+tuple(3+v//2 for v in slots)
        dirs=tuple(s*8 if s<3 else (s-3)*6 for s in sides)
        verts,hidden,leaves=inventory(T,S,slots,roots)
        assert len(leaves)==6 and sum(a[2] for a in verts+hidden)==2
        tally=Counter(matchings=len(ms));accepted=[];excluded=[];split=Counter()
        cache={}
        for m in ms:
            k=metric(sides,m)
            if k<1:continue
            tally["consistent"]+=1
            if k<2:continue
            tally["positive"]+=1
            for bit in range(64):
                tally["signed"]+=1
                cs=contours(m,bit)
                if not {0,2,4}<=set(cs[0]):continue
                tally["corner"]+=1
                if cs not in cache:cache[cs]=component_test(cs,verts,hidden)
                if not cache[cs]:continue
                tally["deficit"]+=1
                key=json.dumps([m,bit],separators=(",",":"))
                if field_exclusion(m,bit,dirs):
                    tally["field"]+=1;excluded.append(key)
                else:
                    tally["remaining"]+=1;accepted.append(key)
                    ls=sorted(len(set(c)&leaves) for c in cs)
                    assert ls in ([2,4],[3,3]),(name,key,ls)
                    split["+".join(map(str,ls))]+=1
        ref=old[name]
        for k,v in ref["tally"].items():assert tally[k]==v,(name,k,tally[k],v)
        hashes={}
        for field,data in (("retained",accepted),("fieldExcluded",excluded)):
            assert len(data)==len(set(data)) and set(data)==set(ref[field]),(name,field)
            hashes[field]=hashlib.sha256("\n".join(sorted(data)).encode()).hexdigest()
        all_results.append(dict(profile=name,tally={k:tally[k] for k in ref["tally"]},sha256=hashes,forest_leaf_splits=dict(split)))
    return dict(scope="finite C3 model, exact key-set equality; geometric entrance not certified",
                archive_md5=MD5,rows=all_results,
                totals={k:sum(r["tally"][k] for r in all_results) for k in all_results[0]["tally"]})

def main():
    raw=Path(sys.argv[1]).read_bytes() if len(sys.argv)>1 else urllib.request.urlopen(URL,timeout=30).read()
    print(json.dumps(audit(raw),ensure_ascii=False,indent=2))
if __name__=="__main__":
    main()
