#!/usr/bin/env python3
"""Independent E1xC1 finite cover and closed slope terminal.
Enumerates all 12-terminal matchings, unlike the W-first published source.
For fixed systems, regenerates mandatory point coordinates in Q(a) and
validates the archived exact dyadic cover with rational Horner intervals.
"""
from fractions import Fraction as Q
from pathlib import Path
from collections import Counter,defaultdict
from functools import lru_cache
from itertools import combinations
import zipfile,hashlib,sys,json,urllib.request,io
from audit_c3 import pairings,sign,URL,MD5
SIDE=(0,0,1,1,2,2,3,4,4,5,6,6)
E=[(i,(i+1)%6 if i<6 else 6+(i-5)%6) for i in range(12)]
TL={0,2,4};SL={6,7,9,10};B={5,8,11}
WEIGHT=(4,6,4,6,4,12,-3,-3,-12,-3,-3,-12)
def key(m,b):return tuple((e,f,(b>>i)&1) for i,(e,f) in enumerate(m))
def cmp(x,y):return sign(x[0]-y[0],x[1]-y[1])
def rref(m):
    A=[[Q(sum(SIDE[e]==i for e in p)) for p in m]+[Q(2 if i<3 else 0),Q(i>=3)] for i in range(7)]
    piv=[];k=0
    for j in range(6):
        i=next((i for i in range(k,7) if A[i][j]),None)
        if i is None:continue
        A[k],A[i]=A[i],A[k];x=A[k][j];A[k]=[y/x for y in A[k]]
        for i in range(7):
            if i!=k and A[i][j]:
                x=A[i][j];A[i]=[u-x*v for u,v in zip(A[i],A[k])]
        piv.append(j);k+=1
    if any(any(r[6:]) for r in A[k:]):return None
    f=[j for j in range(6) if j not in piv];d=len(f)
    ex={j:(tuple(Q(j==i) for i in f),(Q(0),Q(0))) for j in f}
    for i,j in enumerate(piv):ex[j]=(tuple(-A[i][u] for u in f),tuple(A[i][6:]))
    lo=[None]*d;hi=[None]*d
    for v,c in ex.values():
        nz=[i for i,x in enumerate(v) if x]
        if not nz:
            if sign(*c)<=0:return None
        else:
            # Each connected degree-two perimeter component is either fixed
            # or has one independent variable; RREF must exhibit this.
            assert len(nz)==1
            i=nz[0];t=v[i];u=tuple(-x/t for x in c)
            if t>0:lo[i]=u if lo[i] is None or cmp(u,lo[i])>0 else lo[i]
            else:hi[i]=u if hi[i] is None or cmp(u,hi[i])<0 else hi[i]
    if any(l is not None and h is not None and cmp(l,h)>=0 for l,h in zip(lo,hi)):return None
    return (d,[ex[next(i for i,p in enumerate(m) if e in p)] for e in range(12)])
def components(m,b):
    links=[];adj=defaultdict(list)
    for i,(e,f) in enumerate(m):
        for j in (0,1):
            u,v=E[e][j],E[f][j^((b>>i)&1)]
            links.append((u,v,e,f));adj[u].append(v);adj[v].append(u)
    seen=set();cs=[]
    for i in range(12):
        if i in seen:continue
        p=[i];seen.add(i)
        for v in p:
            for w in adj[v]:
                if w not in seen:seen.add(w);p.append(w)
        cs.append(frozenset(p))
    return cs,links
def budget(cs,W):
    # Partition all visible contours other than the actual W, allowing
    # several visible contours per true connected component.
    atoms=[c for c in cs if c!=W]
    @lru_cache(None)
    def rec(rem):
        if not rem:return True
        a,*rest=rem
        for mask in range(1<<len(rest)):
            block=[a]+[j for k,j in enumerate(rest) if mask>>k&1]
            vs=set().union(*(atoms[j] for j in block));t=len(vs&TL);s=len(vs&SL);L=t+s;B0=len(vs&B);r=2+B0-L
            if sum(WEIGHT[v] for v in vs) or t not in (0,3) or s%2 or r<0 or r%2 or 2*(len(block)-1)>r:continue
            if L==2 and s==2 and B0==0:continue
            if rec(tuple(j for k,j in enumerate(rest) if not mask>>k&1)):return True
        return False
    return rec(tuple(range(len(atoms))))
def poly(p=0):return (Q(p),Q(0),Q(0),Q(0))
def add(x,y):return tuple(a+b for a,b in zip(x,y))
def neg(x):return tuple(-a for a in x)
def sub(x,y):return add(x,neg(y))
def mul(x,y):
    r=[Q(0)]*7
    for i,a in enumerate(x):
        for j,b in enumerate(y):r[i+j]+=a*b
    for i in range(6,3,-1):r[i-4]+=3*r[i]
    return tuple(r[:4])
def read(o):return tuple(Q(int(v),int(o["d"])) for v in o["c"])
A=(Q(0),Q(1),Q(0),Q(0));H=(Q(0),Q(0),Q(1),Q(0));Z=poly()
DIR=[(poly(1),Z),(poly(Q(-1,2)),mul(poly(Q(1,2)),H)),(poly(Q(-1,2)),mul(poly(Q(-1,2)),H))]
def vec_add(p,q):return tuple(add(x,y) for x,y in zip(p,q))
def scale(p,s):return tuple(mul(x,s) for x in p)
def J(p):return neg(p[1]),p[0]
def points(L,t,pass_e,owner):
    T=[(Z,Z),None,(poly(2),Z),None,(poly(1),H),None]
    for i in range(3):T[2*i+1]=vec_add(T[2*i],scale(DIR[i],L[2*i]))
    end=vec_add(T[t],scale(J(DIR[(t-1)//2]),L[pass_e]))
    v=2*owner;roots=[(v+5)%6,v+1]
    if 5 not in roots:roots.append(5)
    return [T[v]]+[T[r] for r in roots]+([end] if t in roots else [])
def interval(x,a,b):
    # Horner interval in exact rational arithmetic.
    l=h=Q(0)
    for c in reversed(x):
        z=[l*a,l*b,h*a,h*b];l=min(z)+c;h=max(z)+c
    return l,h
def verify_cover(P,pat,lo,hi):
    spans=[]
    for w in pat["leaves"]:
        a,b=Q(int(w["l"]),int(w["d"])),Q(int(w["h"]),int(w["d"]))
        assert -1<=a<b<=1
        dx,dy=[interval(sub(u,v),lo,hi) for u,v in zip(P[w["i"]],P[w["j"]])]
        if w["axis"]:dx,dy=dy,(-dx[1],-dx[0])
        v=[a*dy[0],a*dy[1],b*dy[0],b*dy[1]];l,h=dx[0]+min(v),dx[1]+max(v)
        s=l if l>0 else -h if h<0 else Q(0)
        assert s*s>hi*hi*(1+max(a*a,b*b)),(pat["id"],w)
        spans.append((a,b))
    r=Q(-1)
    for a,b in sorted(spans):assert a<=r;r=max(r,b)
    assert r==1
    return len(spans)
def audit(raw):
    assert hashlib.md5(raw).hexdigest()==MD5
    with zipfile.ZipFile(io.BytesIO(raw)) as z:
        old=json.loads(z.read("sources/results/team_B_support_one_sample_e1c1_w_first_complete_20261204_0531.json"))
        cert=json.loads(z.read("sources/results/team_A_e1c1_dyadic_orientation_20261204_1238.json"))
    oldfixed={tuple(map(tuple,r["M"])):r for r in old["fixedKeys"]}
    oldfree={tuple(map(tuple,r["M"])):r for r in old["freeKeys"]}
    crows={tuple(map(tuple,r["M"])):r for r in cert["rows"]}
    pats={p["id"]:p for p in cert["patterns"]};br=cert["rootBracket"];lo=Q(int(br[0]),int(br[2]));hi=Q(int(br[1]),int(br[2]));assert lo**4<3<hi**4
    found=set();stats=Counter();checked=set()
    for m in pairings(tuple(range(12))):
        stats["unsigned"]+=1
        sol=rref(m)
        if sol is None:continue
        stats["positiveMetric"]+=1
        d,ex=sol
        for b in range(64):
            cs,links=components(m,b)
            for W in cs:
                if len(W)!=3 or len(W&{1,3})!=1 or len(W&{6,7})!=1 or len(W&{9,10})!=1:continue
                t=next(iter(W&{1,3}));l=next(iter(W&{6,7}));r=next(iter(W&{9,10}))
                # The actual single contour must have three links, one of each unordered pair.
                wl=[(u,v,e,f) for u,v,e,f in links if u in W]
                if {frozenset((u,v)) for u,v,e,f in wl}!={frozenset((t,l)),frozenset((t,r)),frozenset((l,r))}:continue
                if not budget(cs,W):continue
                k=key(m,b);assert k not in found;found.add(k)
                pass_e=next(e for u,v,e,f in wl if {u,v}=={l,r})
                if d:
                    r0=oldfree[k];assert (t,l,r)==(r0["t"],r0["l"],r0["r"])
                    partner={x:y for e,f in m for x,y in ((e,f),(f,e))}
                    assert (l,r) in ((6,9),(7,10)) and partner[6]==9 and pass_e==6
                    ps={partner[t-1],partner[t]};assert ps in ({7,10},{8,11})
                    rs={7,8,10,11}-ps;u,v=sorted(rs);assert partner[u]==v
                    assert ex[t-1][1]==ex[t][1]==(1,0) and not any(ex[t-1][0]+ex[t][0])
                    own=[0,1,1,2,2,0];X=0 if t==1 else 2;Z0=2-X
                    assert sorted(own[e] for e in range(6) if e not in (t-1,t))==sorted([1,X,Z0,Z0])
                    stats["free"]+=1
                else:
                    r0=oldfixed[k];cr=crows[k];assert (t,l,r,pass_e)==(cr["t"],cr["l"],cr["r"],cr["pass"])
                    L=[(x[1][0],x[1][1],Q(0),Q(0)) for x in ex]
                    assert L==[read(v) for v in r0["L"]]
                    P=points(L,t,pass_e,cr["owner"]);pat=pats[cr["pattern"]]
                    assert P==[tuple(read(v) for v in p) for p in pat["P"]]
                    if pat["id"] not in checked:
                        stats["coverLeaves"]+=verify_cover(P,pat,lo,hi);checked.add(pat["id"])
                    stats["fixed"]+=1
    assert found==set(oldfixed)|set(oldfree) and len(checked)==9
    return {"scope":"Independent full pairing enumeration, affine positivity, tree component budget, all fixed point sets and dyadic cover leaves; free-owner lemma reviewed separately","stats":dict(stats),"patterns":len(checked),"exactKeys":True}
if __name__=="__main__":
    raw=Path(sys.argv[1]).read_bytes() if len(sys.argv)>1 else urllib.request.urlopen(URL,timeout=45).read()
    print(json.dumps(audit(raw),indent=2))
