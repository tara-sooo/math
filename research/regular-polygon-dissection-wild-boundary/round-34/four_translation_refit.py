#!/usr/bin/env python3
"""Exact 384-motion square/hexagon refit check. Run with Python 3 (no -O).
Optional argv[1]: FourTranslations/Data.lean from commit
78c2bb806cd3a7f0906d1ee198c0c29d89ad4eb8 of kanicoro0/regular-polygon-four-translations.
The whole-host Hall certificate is self-contained. No network or third-party packages.
"""
import sys
import re
import hashlib
from collections import Counter
from itertools import combinations

if not __debug__:
    raise RuntimeError("run without -O")
# Coordinates in the integer basis 1, S, W, SW, S=sqrt(3), W=sqrt(2S-3)>0.
K=lambda x:(x,0,0,0)
Z=K(0)
S=(0,1,0,0)
W=(0,0,1,0)
def add(a,b): return tuple(x+y for x,y in zip(a,b))
def sub(a,b): return tuple(x-y for x,y in zip(a,b))
def scale(n,a): return tuple(n*x for x in a)
def mul(x,y):
    a,b,c,d=x; e,f,g,h=y
    return (a*e+3*b*f-3*c*g-9*d*h+6*(c*h+d*g),
            a*f+b*e+2*(c*g+3*d*h)-3*(c*h+d*g),
            a*g+c*e+3*(b*h+d*f), a*h+b*g+c*f+d*e)
def si(x): return (x>0)-(x<0)
def s2(a,b):
    if a*b>=0: return si(a) or si(b)
    return si(a)*si(a*a-3*b*b)
def sign(x):
    a,b,c,d=x
    A,B=s2(a,b),s2(c,d)
    if A*B>=0: return A or B
    v=mul((a,b,0,0),(a,b,0,0))
    w=mul((0,0,c,d),(0,0,c,d))
    return A*s2(v[0]-w[0],v[1]-w[1])
def padd(p,q): return (add(p[0],q[0]),add(p[1],q[1]))
def psub(p,q): return (sub(p[0],q[0]),sub(p[1],q[1]))
def pmul(n,p): return (scale(n,p[0]),scale(n,p[1]))
def det(p,q): return sub(mul(p[0],q[1]),mul(p[1],q[0]))
def norm(p): return add(mul(p[0],p[0]),mul(p[1],p[1]))
def rot(p): return scale(-1,p[1]),p[0]
def each_edge(l): return zip(l,l[1:]+l[:1])
# All board coordinates and printed shifts below are scaled by 264.
C=((42,117,-234,-39),(-351,156,117,14))
w=((198,0,0,-66),(198,0,0,66))
sq=[]
for i in range(4):
    sq.append(padd(C,w)); w=rot(w)
hx=[(K(264),Z),(K(132),scale(132,S)),(K(-132),scale(132,S)),
    (K(-264),Z),(K(-132),scale(-132,S)),(K(132),scale(-132,S))]
B=[sq,hx]
O=[C,(Z,Z)]
V=[(K(-198),(0,-132,0,220)),(Z,(0,-132,0,154)),
   (Z,(0,-264,0,286)),(K(198),(0,-132,0,352))]
assert all(sign(sub(K((2*264)**2),norm(psub(b,a))))>0 for h in B for a,b in each_edge(h))
assert len({norm(padd(C,v)) for v in V})==4
assert all(norm(padd(C,v))!=Z for v in V)

# A point (P,d) means (P_x,P_y)/(264*d) in usual coordinates, d>0.
def equal(z,z1): return pmul(z1[1],z[0])==pmul(z[1],z1[0])
def shift(z,v): return (padd(z[0],pmul(z[1],v)),z[1])
def status(k,z):
    """-1 exterior, 0 rim, +1 strict interior of the closed convex host."""
    p,d=z
    return min(sign(det(psub(b,a),psub(p,pmul(d,a)))) for a,b in each_edge(B[k]))
# Tolerance TOL = 1/DEN in physical units (each host edge has length < 2).
DEN=2048
def side_signs(k,z,c):
    # Sign of det(b-a,p-a) - 2*c/DEN in physical coordinates.
    p,d=z
    return [sign(sub(scale(DEN,det(psub(b,a),psub(p,pmul(d,a)))),K(2*c*264**2*d)))
            for a,b in each_edge(B[k])]
def adjusted(k,z,c):
    return min(side_signs(k,z,c))
def separated(z,w):
    p,d=z; q,e=w
    return sign(sub(scale(DEN**2,norm(psub(pmul(e,p),pmul(d,q)))),
                    K((2*264*d*e)**2)))>0

hexrots=[(K(2),Z),(K(1),S),(K(-1),S),(K(-2),Z),
         (K(-1),scale(-1,S)),(K(1),scale(-1,S))]
def sym(k,s,z,inverse=False):
    n=len(B[k]); r=s%n; mirror=s>=n; p,d=z
    x,y=psub(p,pmul(d,O[k]))
    if inverse and not mirror: r=(-r)%n
    if k==0:
        if mirror:
            f=sub(S,K(1))
            x,y=sub(mul(f,y),mul(W,x)),add(mul(f,x),mul(W,y))
        for _ in range(r): x,y=scale(-1,y),x
    else:
        if mirror: y=scale(-1,y)
        u,v=hexrots[r]
        x,y=sub(mul(u,x),mul(v,y)),add(mul(v,x),mul(u,y)); d*=2
    return padd((x,y),pmul(d,O[k])),d
for k in (0,1):
    n=len(B[k])
    for s in range(2*n):
        for v,a in enumerate(B[k]):
            expected=B[k][(s%n+(1 if s<n else -1)*v)%n]
            assert equal(sym(k,s,(a,1)),(expected,1))
            assert equal(sym(k,s,(expected,1),True),(a,1))
def move(m,z,back=False):
    c,s,t=m
    if back: return sym(0,s,shift(sym(1,t,z),pmul(-1,V[c])),True)
    return sym(1,t,shift(sym(0,s,z),V[c]),True)

def grid_filter(k,D=8):
    n=len(B[k]); samples=[(j,a,b) for a in range(D+1)
                           for b in range(D+1-a) for j in range(n)]
    masks=[]
    for c in range(4):
        ins={}
        for j,a,b in samples:
            p=padd(padd(pmul(a,B[k][j]),pmul(b,B[k][(j+1)%n])),
                   pmul(D-a-b,O[k]))
            z=shift((p,D),pmul(-1 if k else 1,V[c]))
            ins[j,a,b]=adjusted(1-k,z,-1)>=0
        for s in range(2*n):
            mask=0; r=s%n
            for bit,(j,a,b) in enumerate(samples):
                idx=((r+j)%n,a,b) if s<n else ((r-j-1)%n,b,a)
                if ins[idx]: mask|=1<<bit
            masks.append(mask)
    full=(1<<len(samples))-1
    return [(c*2*n,j,l) for c in range(4) for j in range(c*2*n,len(masks))
            for l in range(j,len(masks))
            if masks[c*2*n]|masks[j]|masks[l]==full]

A,H=grid_filter(0),grid_filter(1)
assert (len(A),len(H))==(67,5)
poses=set()
for u in A:
    for v in H:
        for w in (v,(v[0],v[2],v[1])):
            if all(x//8==y//12 for x,y in zip(u,w)):
                poses.add(tuple((x//8,x%8,y%12) for x,y in zip(u,w)))
assert len(poses)==78
# Strict reverse-Hall witnesses. Search over these seven rational source points,
# verifying two distinct admissible target images and every competing inverse exactly.
roots=[(3,7),(7,-3),(-2,-3),(-4,3),(-3,-4),(-4,-4),(2,6)]
def witness(m,root):
    a,b=root
    z=((K(264*a),K(264*b)),12)
    if status(0,z)!=1: return False
    hit=[]
    for i,g in enumerate(m):
        y=move(g,z)
        assert equal(move(g,y,True),z)
        if adjusted(1,y,1)!=1: continue
        if all(adjusted(0,move(h,y,True),-2)==-1 for j,h in enumerate(m) if i!=j):
            hit.append(y)
    return any(separated(y,w) for y,w in combinations(hit,2))
counts=[0]*len(roots)
for m in sorted(poses):
    j=next((j for j,z in enumerate(roots) if witness(m,z)),None)
    assert j is not None,("unresolved pose",m)
    counts[j]+=1
assert counts==[34,17,9,8,4,4,2],counts
print("two-way necessary grid counts:",len(A),len(H))
print("paired normalized triples:",len(poses),"strict reverse-Hall witnesses:",counts)
print("unresolved normalized triples: 0; uniform two-sided pose-metric tolerance:",1,"/",DEN)

def mesh_audit(txt):
    """Optional independent comparisons to the upstream finite mesh (not needed above)."""
    raw=txt.encode("utf-8")
    assert hashlib.sha1(b"blob "+str(len(raw)).encode()+b"\0"+raw).hexdigest()==(
        "1234b006036d8bfe90d019e0e7e050e94dd32f45")
    pattern=r"⟨⟨([^⟩]+)⟩, ⟨([^⟩]+)⟩⟩"
    def pairs(t):
        return [(tuple(map(int,a.split(","))),tuple(map(int,b.split(","))))
                for a,b in re.findall(pattern,t)]
    pts=[pairs(txt.split("def "+k+" : Mesh where")[1].split("rim :=")[0])
         for k in ("square","hexagon")]
    assert tuple(pts[0][i] for i in (33,0,5,45))==tuple(B[0])
    groups=[]
    for c,t in enumerate(re.split(r"def batch[A-D] : Batch where",txt)[1:]):
        s,t=t.split("pairs :=",1)
        assert pairs(s)==[V[c]]
        groups.append(pairs(t.split("/--")[0]))
    assert list(map(len,groups))==[19,15,19,11]
    assert all(padd(pts[0][i],V[c])==pts[1][j]
               for c,g in enumerate(groups) for s,t in g for i,j in zip(s,t))
    def tri_key(t,ps): return tuple(sorted(norm(psub(ps[a],ps[b])) for a,b in each_edge(t)))
    def area(t,ps): return det(psub(ps[t[1]],ps[t[0]]),psub(ps[t[2]],ps[t[0]]))
    keys=[[tri_key(t,pts[0]) for t,_ in g] for g in groups]
    target=Counter(tri_key(u,pts[1]) for g in groups for _,u in g)
    unique=[sum(len(set(k))==3 and target[k]==1 for k in col) for col in keys]
    assert unique==[19,12,18,9]
    print("uniquely forced scalene triangles per color:",unique)
    total=scale(3*264**2,S)
    areas=[]
    for g in groups:
        a=Z
        for t,_ in g: a=add(a,area(t,pts[0]))
        areas.append(a)
    assert all(sign(sub(scale(3,total),scale(8,a)))>0 for a in areas)
    assert all(sign(sub(total,scale(6,areas[c])))>=0 for c in [1,3])
    counts=[]
    for g in groups:
        hit=0
        for j in range(4):
            for a in (2,3):
                p=padd(pmul(a,sq[j]),pmul(5-a,sq[(j+1)%4]))
                if any(all(sign(det(psub(pts[0][v],pts[0][u]),psub(p,pmul(5,pts[0][u]))))>=0
                           for u,v in each_edge(t)) for t,_ in g): hit+=1
        counts.append(hit)
    assert counts==[2,3,2,1]
    print("batch incidences on eight 2/5 or 3/5 rim marks:",counts)
if len(sys.argv)>1:
    with open(sys.argv[1],"rb") as f: mesh_audit(f.read().decode("utf-8"))
