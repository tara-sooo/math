"""Exact source/target sample and area-only certificate. Standard Python 3.
For any translations Y_i, operator-norm distance <=1/200 from the three
reference maps below is excluded for any fractional area allocation.
No planar connectedness or rim-selection statement is used.
Written to accompany solid_samples_and_one_rank_two_window.md."""
from fractions import Fraction as F

class I:
    def __init__(self,a,b=None):
        if isinstance(a,I): self.lo,self.hi=a.lo,a.hi
        else: self.lo,self.hi=F(a),F(a if b is None else b)
        assert self.lo<=self.hi
    def __add__(a,b):
        b=I(b); return I(a.lo+b.lo,a.hi+b.hi)
    __radd__=__add__
    def __neg__(a): return I(-a.hi,-a.lo)
    def __sub__(a,b): return a+(-I(b))
    def __rsub__(a,b): return I(b)+(-a)
    def __mul__(a,b):
        b=I(b); v=[s*t for s in (a.lo,a.hi) for t in (b.lo,b.hi)]
        return I(min(v),max(v))
    __rmul__=__mul__

def bounds(l,h,d=10**6): return I(F(l,d),F(h,d))
h=bounds(1316074,1316075); r=bounds(759835,759836); root=bounds(1732050,1732051)
assert h.lo**4<3<h.hi**4 and r.lo**4<F(1,3)<r.hi**4
assert root.lo**2<3<root.hi**2


# Slots 0:6 are the three positions, 6:16 are unused and identically zero.
# Slots 16:18 represent the receiver y; last is the constant.
# Nominal angular coefficients are rational, host constants are interval-bounded.
from itertools import combinations,product
from math import gcd,lcm
from functools import reduce
SCALE=10**6
ETA=F(1,200) # spectral-norm radius for each true matrix around the exact reference
DIM=18
def one(c=0):
    return [I(0)]*DIM+[I(c)]
def var(i):
    x=one();x[i]=I(1);return x
def plus(a,b):return [s+t for s,t in zip(a,b)]
def minus(a,b):return [s-t for s,t in zip(a,b)]
def times(a,k):return [v*k for v in a]
def pt(a):return [one(v) for v in a]
def xy(i):return [var(i),var(i+1)]
def padd(a,b):return [plus(p,q) for p,q in zip(a,b)]
def psub(a,b):return [minus(p,q) for p,q in zip(a,b)]
def mm(M,x):return [plus(times(x[0],a),times(x[1],b)) for a,b in M]
def sguard(p):
    x,y=p
    return [y,times(minus(minus(one(h),y),times(x,root)),F(1,2)),times(plus(minus(one(h),y),times(x,root)),F(1,2))]
def qguard(p):
    x,y=p
    return [x,minus(one(1),x),y,minus(one(1),y)]
V=[(I(0),h),(-r,I(0)),(r,I(0))]
Q=[(I(a),I(b)) for a,b in ((0,0),(1,0),(1,1),(0,1))]
U=[]
for A,e in zip((10754,478,-567),(-1,1,-1)):
    B=1000;c=F(B*B-A*A,B*B+A*A);s=F(2*A*B,B*B+A*A)
    U.append(tuple(tuple(I(x) for x in row) for row in ((c,-e*s),(s,e*c))))
def f(i,x):return padd(mm(U[i],psub(x,pt(V[i]))),xy(2*i))
def g(i,y):return padd(mm(tuple(zip(*U[i])),psub(y,xy(2*i))),pt(V[i]))
def normalize(row):
    g=reduce(gcd,map(abs,row))
    return tuple(int(v//g) for v in row) if g else tuple(row)
def linear(row,outer):
    # For each variable |v_j|<=2. Round all nonconstant coefficients to the
    # nearest grid point and push the TOTAL coefficient error into the constant.
    scaled=[I(q.lo*SCALE,q.hi*SCALE) for q in row]
    co=[round((q.lo+q.hi)/2) for q in scaled[:-1]]
    err=2*sum(max(abs(q.lo-c),abs(q.hi-c)) for q,c in zip(scaled,co))
    from math import floor,ceil
    c=ceil(scaled[-1].hi+err) if outer else floor(scaled[-1].lo-err)
    return normalize(co+[c])
def obstruction():
    y=xy(16);x1,x2=g(1,y),g(2,y)
    W=qguard(y)+sguard(x1)+sguard(x2)
    for x,j,face in ((x1,0,2),(x1,2,3),(x2,0,2),(x2,1,1)):
        W.append(times(qguard(f(j,x))[face],-1))
    W.append(times(minus(x2[0],x1[0]),F(1,2)))
    out=[linear(minus(row,one(F(1,1000)+(0 if j<4 else F(3,2)*ETA if j<10 or j==14 else 3*ETA))),False) for j,row in enumerate(W)]
    # Explicit auxiliary bounds avoid circularly assuming the produced y bounded.
    for j in (16,17):
        for sign in (-1,1):
            v=[0]*(DIM+1);v[j]=sign;v[-1]=2;out.append(tuple(v))
    return out
def project(R):
    W=[row[-3:-1] for row in R];N=len(W); out=[]
    def det(a,b):return a[0]*b[1]-a[1]*b[0]
    def push(ids,ws):
        row=tuple(sum(R[i][j]*w for i,w in zip(ids,ws)) for j in range(DIM+1))
        assert row[-3:-1]==(0,0)
        q=normalize(row[:-3]+(row[-1],))
        if q not in out:out.append(q)
    for i,a in enumerate(W):
        if a==(0,0):push([i],[1])
    for i,j in combinations(range(N),2):
        a,b=W[i],W[j]
        if det(a,b)==0 and sum(p*q for p,q in zip(a,b))<0:
            k=0 if a[0]!=0 else 1;push([i,j],[abs(b[k]),abs(a[k])])
    for i,j,k in combinations(range(N),3):
        a,b,c=W[i],W[j],W[k];v=[det(b,c),det(c,a),det(a,b)]
        if min(v)>0 or max(v)<0:push([i,j,k],list(map(abs,v)))
    return out
# Each sample gives one of three necessary assignments, checked in translation-space only.
def sample_points():
    gen=[]
    for side,src in enumerate((V,Q)):
        for e in range(len(src)):
            a,b=src[e],src[(e+1)%len(src)]
            for t in (F(j,37) for j in range(1,37)):
                gen.append((side,tuple(s+(u-s)*t for s,u in zip(a,b))))
    for a,b in product(range(1,13),repeat=2):
        gen.append((1,(I(F(a,13)),I(F(b,13)))))
        if a+b<13:gen.append((0,tuple(x+(y-x)*F(a,13)+(z-x)*F(b,13) for x,y,z in zip(*V))))
    return [(1,x) for x in Q]+gen
def sample_rows(i,tag,p):
    rows=sguard(g(i,pt(p))) if tag else qguard(f(i,pt(p)))
    z=F(3,2)*ETA if tag else F(8,5)*ETA
    s=[linear(plus(v,one(z)),True) for v in rows]
    out=[]
    for v in s:
        a,b=v[2*i:2*i+2];assert all(q==0 for j,q in enumerate(v[:-1]) if not 2*i<=j<2*i+2)
        out.append((a,b,v[-1]))
    return out

TREE=[100,[296,-1,-1,[47,-1,[304,[32,-1,[13,[178,-1,[66,-1,-1,[172,-1,[61,-1,-1,[278,-1,-1,[3,-1,-1,[148,[246,-1,-1,[161,[251,-1,-1,[21,-1,[201,-1,[0,[171,-1,[218,-1,-1,[253,[164,-1,[212,-1,-1,[208,-1,-2,[49,-1,-2,[203,-1,[205,-1,-2,-2],-1]]]],-1],-1,[202,-1,[210,-1,[166,[17,-1,[255,[169,-1,[216,-1,-1,[254,[167,-1,[215,-1,-1,-2],-1],-1,[168,[16,-1,[214,-1,-2,-2],-1],[215,-1,-1,-2],-1]]],-1],-1,[169,[15,-1,[14,[170,-1,[217,-1,-1,[216,-1,-2,-2]],-1],[217,-1,-2,[216,-1,-2,-2]],-1],-1],[216,-1,-1,[214,-1,-2,-2]],-1]],-1],[214,-1,-1,-2],-1],[166,[17,-1,[255,[169,-1,[254,[167,-1,[48,-1,[205,-1,-2,-2],[205,-1,-2,-1]],-1],-1,[168,[16,-1,[204,-1,[205,-1,-2,-2],-2],-1],[205,-1,-2,-2],-1]],-1],-1,[204,-1,[16,[168,-1,[167,[205,-1,-2,-2],[206,-1,-2,-2],-1],-1],[170,[14,-1,-2,-1],[205,-1,-2,-2],-1],-1],-1]],-1],[206,-1,-2,-2],-1]],-1]]],-1],-1,[205,-1,[167,[17,-1,[14,[170,-1,[217,-1,-1,[15,[169,-1,[216,-1,-1,[16,[168,-1,[215,-1,-1,[211,-1,-2,[206,-1,-2,-2]]],-1],[212,-1,-2,[206,-1,[168,[207,-1,-2,-2],[207,-1,-2,-2],-1],-2]],-1]],-1],[215,-1,-2,[206,-1,[169,[207,-1,[214,-1,-2,[208,-1,-2,-2]],-2],[214,-1,-2,[207,-1,[213,-1,-2,-2],-2]],-1],-2]],-1]],-1],[206,-1,[171,[218,-1,-2,[217,-1,-2,[207,-1,[216,-1,-2,[208,-1,[215,-1,-2,[209,-1,-2,-2]],-2]],-2]]],[218,-1,-1,[217,-1,-2,[216,-1,-2,[170,[207,-1,[215,-1,-2,[208,-1,[214,-1,-2,-2],-2]],-2],[207,-1,[215,-1,-2,[208,-1,[214,-1,-2,-2],-2]],-2],-1]]]],-1],-2],-1],-1],[215,-1,-1,[209,-1,[164,[14,[213,-1,-2,-2],-2,-1],[212,-1,-1,-2],-1],-2]],-1],-1]],-1],-1]],[210,-1,-1,[52,-1,-1,[155,[0,[49,-1,-2,[203,-1,[206,-1,-2,-2],-1]],-1,[205,-1,-2,-1]],-1,-1]]],-1]],-1,-1]]]],-1]],-1],-1,-1],-1],-1,-1],-1]],-1,-1]
from functools import lru_cache
points=sample_points()
@lru_cache(None)
def guards(j,i):
    tag,p=points[j];return sample_rows(i,tag,p)
outs=tuple(tuple(list(v[:6])+[v[-1]]) for v in project(obstruction()))
assert len(outs)==205
def clip(P,s):
    if not P:return P
    a,b,c=s
    d=[a*x+b*y+c for x,y in P]
    if min(d)>=0:return P
    if max(d)<0:return ()
    A=[]
    for i,z in enumerate(d):
        j=(i+1)%len(d);w=d[j]
        if z>=0:A.append(P[i])
        if z*w<0:
            A.append(tuple((z*q-w*p)/(z-w) for p,q in zip(P[i],P[j])))
    return tuple(dict.fromkeys(A))
def cut(P,rows):
    for row in rows:P=clip(P,row)
    return P
def audit(tree):
    counters=[0,0,0,0];used=set();worst=None
    start=tuple((F(i),F(j)) for i,j in ((0,0),(1,0),(1,1),(0,1)))
    def rec(A,t,depth):
        nonlocal worst
        counters[3]=max(counters[3],depth)
        if t==-1:
            assert any(not p for p in A);counters[1]+=1;return
        assert all(A)
        if t==-2:
            for row in outs:
                lo=F(row[-1])+sum(min(x*row[2*i]+y*row[2*i+1] for x,y in A[i]) for i in range(3))
                assert lo>=0
                sc=max(max(map(abs,row)),1);rat=lo/sc
                worst=rat if worst is None else min(worst,rat)
            counters[2]+=1;return
        assert type(t)==list and len(t)==4
        j=t[0];assert type(j)==int and 0<=j<len(points)
        used.add(j);counters[0]+=1
        for i in range(3):
            B=list(A);B[i]=cut(A[i],guards(j,i))
            rec(B,t[i+1],depth+1)
    rec([start]*3,tree,0)
    assert counters[1]+counters[2]==2*counters[0]+1 and worst>0
    from collections import Counter
    print('used',len(used),'by tag (0 source, 1 target)',dict(Counter(points[j][0] for j in used)),
          'branches empty rank2 maxdepth',counters,'exact minimum normalized row margin',worst)
if __name__=='__main__':audit(TREE)
