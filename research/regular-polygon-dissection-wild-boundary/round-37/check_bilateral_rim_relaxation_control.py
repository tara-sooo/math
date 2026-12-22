"""Exact separation control for the triangle-square proof-strategy audit.
Python 3 stdlib only. Coordinates use rational outward intervals.
"""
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

def add(a,b):return tuple(i+j for i,j in zip(a,b))
def sub(a,b):return tuple(i-j for i,j in zip(a,b))
def mul(k,a):return tuple(i*k for i in a)
def mv(M,p):return tuple(sum(i*j for i,j in zip(row,p)) for row in M)
def interp(a,b,t):return add(a,mul(t,sub(b,a)))
def point(x,y):return (I(x),I(y))
def pm(x,y):return point(F(x,1000),F(y,1000))
V=[point(0,h),point(-r,0),point(r,0)]
Q=[point(0,0),point(1,0),point(1,1),point(0,1)]
Y=[pm(811,986),pm(703,14),pm(944,19)]
t=[F(i,1000) for i in (315,259,195)]; u=[F(i,1000) for i in (404,660,982)]
p=[interp(V[i],V[(i+1)%3],t[i]) for i in range(3)]
q=[interp(Q[(i+1)%4],Q[(i+2)%4],u[i]) for i in range(3)]
z,w=pm(-351,394),pm(708,43)
M=[]
for A,e in zip((10754,478,-567),(-1,1,-1)):
    B=1000; c=F(B*B-A*A,B*B+A*A); s=F(2*A*B,B*B+A*A)
    assert c*c+s*s==1
    M.append(((c,-e*s),(s,e*c)))
def f(i,x): return add(Y[i],mv(M[i],sub(x,V[i])))
def g(i,y): return add(V[i],mv(list(zip(*M[i])),sub(y,Y[i])))
def S(x):
    a,b=x; return [b,(h-b-root*a)*F(1,2),(h-b+root*a)*F(1,2)]
def T(x):
    a,b=x; return [a,1-a,b,1-b]
necessary=S(z)+T(w)
for i,cc in enumerate(((0,1),(2,),(3,))):
    for x in (p[i-1],V[i],p[i],z): necessary+=T(f(i,x))
    for y in (q[i-1],q[i],w)+tuple(Q[j] for j in cc): necessary+=S(g(i,y))
margin=min(b.lo for b in necessary)
assert margin>F(1,100)
# A target disk and two disjoint source disks whose other moves miss the target.
y=pm(730,200); xs=[g(i,y) for i in (1,2)]
seek=[s.lo for s in T(y)]
for i,x in zip((1,2),xs):
    seek.extend(s.lo for s in S(x))
    for j in range(3):
        if j!=i: seek.append(-min(s.hi for s in T(f(j,x))))
seek.append((xs[1][0]-xs[0][0]).lo/2)
assert min(seek)>F(8,100)
print("PASS: marked rim + two common points: strict margin > 1/100")
print("PASS: 2-to-1 disks: all margins > 8/100; radius 1/100 works")
# Three target points in the interiors of the chosen arcs have only their
# own geometrically possible label, even before selecting amorphous pieces.
for i,(edge,k) in enumerate(((1,7),(2,21),(3,27))):
    a=interp(Q[edge],Q[(edge+1)%4],F(k,50))
    for j in range(3):
        slack=S(g(j,a))
        if i==j: assert min(t.lo for t in slack)>F(1,10)
        else: assert -min(t.hi for t in slack)>F(1,10)
print("PASS: strict unique geometric label on each of three open square rim arcs")
