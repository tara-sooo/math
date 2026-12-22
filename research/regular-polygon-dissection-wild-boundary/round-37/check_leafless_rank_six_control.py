"""Exact equal-area, leaf-free order-six Hall comparison for three plane isometries.
Standard-library Python only. The graph on eleven centers per tag lifts to all the
closed disks of radius 1/1000. No floating-point arithmetic is used."""
from fractions import Fraction as F
u=(F(3,5),F(4,5));w=(F(-3,5),F(4,5))
def mul(x,y):return (x[0]*y[0]-x[1]*y[1],x[0]*y[1]+x[1]*y[0])
def conj(x):return (x[0],-x[1])
def neg(x):return (-x[0],-x[1])
def h(x): y=mul(u,x);return (y[0]+1,y[1])
def hi(x):return mul(conj(u),(x[0]-1,x[1]))
def k(x):return mul(w,conj(x))
def p(a):
 b=(2-a[0],-a[1]);x=hi(a)
 S=[a,neg(a),b,neg(b),x,neg(x)];T=S[:5]
 return S,T
S,T=p((10,8)); A,B=p((100,70)); L=S+[k(c) for c in B];R=T+[k(c) for c in A]
nhood=lambda x,srcdst,M:[srcdst.index(z) for z in (x,neg(x),M(x)) if z in srcdst]

from itertools import combinations
def d2(a,b):return (a[0]-b[0])**2+(a[1]-b[1])**2
rho=F(1,1000)
assert len(set(L))==len(L)==11 and len(set(R))==len(R)==11
for U,V,M in ((L,R,h),(R,L,hi)):
    assert all(d2(a,b)>4*rho*rho for a,b in combinations(U,2))
    for a in U:
        for y in (a,neg(a),M(a)):
            assert all(y==b or d2(y,b)>4*rho*rho for b in V)
    NN=[set(nhood(a,V,M)) for a in U]
    assert min(map(len,NN))>=2
    totals=[sum(len(set().union(*(NN[j] for j in ix)))<t
                for ix in combinations(range(11),t)) for t in range(1,7)]
    assert totals==[0,0,0,0,0,1]
    print('PASS: positive disk clearance, minimum two neighbors; shortages by source size 1..6:',totals)
