#!/usr/bin/env python3
"""Exact finite F1xD5 tree contour audit. Enumerate paths and cut-compatible
marked contours rather than relying on the archive's generated bank words.
"""
from collections import Counter, defaultdict
from fractions import Fraction as Q
from itertools import product,permutations
from functools import lru_cache
from pathlib import Path
import hashlib,io,json,sys,urllib.request,zipfile
from audit_c3 import pairings,sign,URL,MD5
E=[(i,(i+1 if i!=6 and i!=11 else 0 if i==6 else 7)) for i in range(12)]
SIDE=(0,0,0,1,1,2,2,3,4,5,5,6)
TROOT={1,2,4,6};SROOT={7,8,10};LEAVES={0,3,5,9,11}
def trace(m,b):
    adj=defaultdict(list)
    for i,(e,f) in enumerate(m):
        for j in (0,1):
            u,v=E[e][j],E[f][j^((b>>i)&1)];idx=2*i+j
            adj[u].append((v,idx));adj[v].append((u,idx))
    cs=[];seen=set()
    for u in range(12):
        if u in seen:continue
        v=u;last=-1;cycle=[];links=[]
        while True:
            assert v not in seen
            seen.add(v);cycle.append(v)
            q,idx=next(a for a in adj[v] if a[1]!=last)
            links.append((v,q));last=idx;v=q
            if v==u:break
        cs.append((tuple(cycle),tuple(links)))
    return cs
@lru_cache(None)
def metric(m):
    A=[[Q(sum(SIDE[e]==i for e in p)) for p in m]+[Q(2 if i<3 else 0),Q(i>=3)] for i in range(7)]
    piv=[];r=0
    for j in range(6):
        k=next((k for k in range(r,7) if A[k][j]),None)
        if k is None:continue
        A[k],A[r]=A[r],A[k];d=A[r][j];A[r]=[x/d for x in A[r]]
        for k in range(7):
            if k!=r and A[k][j]:
                d=A[k][j];A[k]=[x-d*y for x,y in zip(A[k],A[r])]
        piv.append(j);r+=1
    if any(not any(a[:6]) and any(a[6:]) for a in A):return None
    if r<6:return ()
    lengths=[tuple(A[j][6:]) for j in range(6)]
    if any(sign(*x)<=0 for x in lengths):return False
    return tuple(lengths)
def cutok(order,links):
    pos={v:i for i,v in enumerate(order)}
    intervals=[tuple(sorted((pos[a],pos[b]))) for a,b in links]
    return all(i!=j for i,j in intervals) and all(sum(i<=k<j for i,j in intervals)==2 for k in range(len(order)-1)) and all(sum(i<k<j for i,j in intervals)==1 for k in range(1,len(order)-1))
def validW(c,links):
    if not {9,11}<=set(c) or set(c)&{7,8}:return False
    t=set(c)&TROOT;s=set(c)&SROOT
    if len(t)!=len(s)+1 or len(c)!=2+len(t)+len(s):return False
    for p in permutations(t):
        for q in permutations(s):
            order=(9,)+tuple(v for z in zip(p,q) for v in z)+(p[-1],11)
            if cutok(order,links):return True
    return False
def path_options(leaf,roots):
    # Every arm enters the hidden S triple from a T special point.
    def visit(p,angle,left):
        if p[-1]<7:yield p,angle
        for v in left:
            if (v<7)==(p[-1]<7):continue
            a=(3 if v in (7,8) else 6)-angle
            if 0<a<6:yield from visit(p+(v,),a,left-{v})
    return list(visit((leaf,),2,set(roots)))
def sig(links):return tuple(sorted(tuple(sorted(p)) for p in links))
@lru_cache(None)
def Ysignatures(verts):
    roots=set(verts)-{0,3,5}
    arms=[path_options(v,roots) for v in (0,3,5)]
    result=set()
    for a,b,c in product(*arms):
        ps=[a[0],b[0],c[0]]
        if sum(x[1] for x in (a,b,c))!=12:continue
        allv=[v for p in ps for v in p]
        if len(set(allv))!=len(allv) or set(allv)!=set(verts):continue
        # Enumerate two visits at each degree-two mark. The center has
        # one cyclic order up to global reversal, with each arm traversed twice.
        for bits in product((0,1),repeat=len(roots)):
            bv=dict(zip(sorted(roots),bits));word=[]
            for p in ps:
                word+=list(reversed([v for v in p[1:] if bv[v]]))+[p[0]]+[v for v in p[1:] if not bv[v]]
            result.add(sig(zip(word,word[1:]+word[:1])))
    return result
def audit(raw):
    assert hashlib.md5(raw).hexdigest()==MD5
    with zipfile.ZipFile(io.BytesIO(raw)) as z:old=json.loads(z.read("sources/results/support_general_a5_coverage_f1d5_tree_bank_independent_20261204_1316.json"))["rows"]
    got=[];stats=Counter();patterns=Counter()
    for m in pairings(tuple(range(12))):
        stats["match"]+=1
        L=metric(m)
        if L is None:continue
        stats["consistent"]+=1
        if L is False:continue
        stats["positiveOrFree"]+=1
        for b in range(64):
            cs=trace(m,b);Y=next(z for z in cs if 0 in z[0]);W=next(z for z in cs if 9 in z[0])
            if Y==W or not {0,3,5}<=set(Y[0]) or not validW(*W):continue
            if sig(Y[1]) not in Ysignatures(tuple(sorted(Y[0]))):continue
            assert L,"deficient rank"
            leng=[L[next(j for j,p in enumerate(m) if e in p)] for e in range(7)]
            names={(Q(1),Q(-1,2)):"b",(Q(0),Q(1)):"a",(Q(2),Q(-1)):"d"}
            p="".join(names[x] for x in leng)
            assert p in ("bbadada","babdada","babadad","abbadad"),p
            # Four explicit sequences; keep exact comparison to archived row below.
            patterns[p]+=1;got.append((m,b,leng));stats["keys"]+=1
    ref={(tuple(map(tuple,x["m"])),x["mask"]):[(Q(p,d),Q(q,d)) for p,q,d in x["lengths"]] for x in old}
    assert len(got)==len(ref)==16 and all(ref[m,b]==L for m,b,L in got)
    return {"scope":"complete F1D5 finite tree contour cover, exact length vectors; local triangle area proof separate","stats":dict(stats),"patterns":dict(patterns),"exactKeys":True}
if __name__=="__main__":
    raw=Path(sys.argv[1]).read_bytes() if len(sys.argv)>1 else urllib.request.urlopen(URL,timeout=45).read()
    print(json.dumps(audit(raw),indent=2))
