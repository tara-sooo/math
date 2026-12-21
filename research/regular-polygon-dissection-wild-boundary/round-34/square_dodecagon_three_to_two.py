"""Exact original-map solid, two-point, and three-to-two Hall certificates.

Standard Python only. Coordinates live in Q(sqrt(3)); no float geometry,
fixed mesh, or epsilon is used. Run: python square_dodecagon_three_to_two.py
"""
from dataclasses import dataclass
from fractions import Fraction as F
from itertools import combinations


@dataclass(frozen=True)
class K:
    a: F = F(0)
    b: F = F(0)
    @staticmethod
    def lift(x):
        return x if isinstance(x, K) else K(F(x))
    def __add__(x,y):
        y=K.lift(y); return K(x.a+y.a,x.b+y.b)
    __radd__=__add__
    def __neg__(x): return K(-x.a,-x.b)
    def __sub__(x,y): return x+(-K.lift(y))
    def __rsub__(x,y): return K.lift(y)+(-x)
    def __mul__(x,y):
        y=K.lift(y); return K(x.a*y.a+3*x.b*y.b,x.a*y.b+x.b*y.a)
    __rmul__=__mul__
    def __truediv__(x,y):
        y=K.lift(y); n=y.a*y.a-3*y.b*y.b
        assert n != 0
        return K((x.a*y.a-3*x.b*y.b)/n,(x.b*y.a-x.a*y.b)/n)
    def sign(x):
        a,b=x.a,x.b
        if not a: return (b>0)-(b<0)
        if not b or (a>0)==(b>0): return (a>0)-(a<0)
        d=a*a-3*b*b
        assert d != 0  # sqrt(3) is irrational
        return ((a>0)-(a<0))*((d>0)-(d<0))


Z=K(); U=K(F(1)); R=K(F(0),F(1)); H=U/2; A=R/2
def k(n,d=1):return K(F(n,d))
def add(x,y):return x[0]+y[0],x[1]+y[1]
def sub(x,y):return x[0]-y[0],x[1]-y[1]
def mul(t,x):return t*x[0],t*x[1]
def dot(x,y):return x[0]*y[0]+x[1]*y[1]
def det(x,y):return x[0]*y[1]-x[1]*y[0]
def area2(p):return sum((det(a,b) for a,b in zip(p,p[1:]+p[:1])),Z)
def dim2(p):return len(p)>2 and area2(p).sign()!=0
def ccw(p):return p if area2(p).sign()>=0 else p[::-1]
def edges(p):
    p=ccw(p)
    for x,y in zip(p,p[1:]+p[:1]):
        d=sub(y,x)
        if d!=(Z,Z):
            n=(d[1],-d[0]);yield n,dot(x,n)
def clip(p,L,side=1):
    """Closed halfplane clipping; retain only positive area polygons."""
    if not p:return []
    n,c=L;r=[];x=p[-1];g=side*(dot(n,x)-c)
    for y in p:
        h=side*(dot(n,y)-c)
        if (g.sign()<=0)!=(h.sign()<=0):
            r.append(add(x,mul(g/(g-h),sub(y,x))))
        if h.sign()<=0:r.append(y)
        x,g=y,h
    return ccw(r) if dim2(r) else []
def minus(p,q):
    r=[]
    for L in edges(q):
        d=clip(p,L,-1)
        if d:r.append(d)
        p=clip(p,L)
        if not p:break
    return r
def remove(cells,q):return [d for p in cells for d in minus(p,q)]
def inter(p,q):
    for L in edges(q):
        p=clip(p,L)
        if not p:break
    return p
def cells(P,other):
    out=[P]
    for q in other:out=remove(out,q)
    assert not out, "not a full solid cover"
    exc=[]
    for i in range(3):
        x=[P]
        for j in range(3):
            if j!=i:x=remove(x,other[j])
        assert x # nondegenerate one-choice region at this tag and label
        exc.append(x)
    return exc

S=[(A,A),(-A,A),(-A,-A),(A,-A)]
T=[(U,Z),(A,H),(H,A),(Z,U),(-H,A),(-A,H),(-U,Z),
   (-A,-H),(-H,-A),(Z,-U),(H,-A),(A,-H)]
b=k(367,1000); c=k(11,50); d=k(33,200)+R/k(10**7)
def f(i,z):
    x,y=z
    return [(x-b,y),(d-y,x+c),(x+c,-y-d)][i]
def inv(i,z):
    x,y=z
    return [(x+b,y),(y-c,d-x),(x-c,-y-d)][i]

def ranks_1_and_2(P,Q,motion,back):
    exc=cells(P,[ccw([back(i,v) for v in Q]) for i in range(3)])
    im=[[ccw([motion(i,v) for v in cell]) for cell in C] for i,C in enumerate(exc)]
    checked=0
    for i,j in combinations(range(3),2):
        for a in im[i]:
            for b in im[j]:
                checked+=1
                assert not inter(a,b),"positive-area forced-image collision"
    return [len(C) for C in exc],checked

def has_disk(P,x,r):
    for n,c0 in edges(P):
        g=c0-dot(n,x)
        if g.sign()<=0 or (g*g-r*r*dot(n,n)).sign()<=0:return False
    return True
def misses_disk(P,x,r):
    for n,c0 in edges(P):
        h=dot(n,x)-c0
        if h.sign()>0 and (h*h-r*r*dot(n,n)).sign()>0:return True
    return False
def separate(X,r):
    return all((dot(sub(x,y),sub(x,y))-4*r*r).sign()>0 for x,y in combinations(X,2))

if __name__=="__main__":
    assert area2(S)==area2(T)==k(6)
    L=ranks_1_and_2(S,T,f,inv); U_=ranks_1_and_2(T,S,inv,f)
    print("source solid; forced cells and exact pair intersections:",L)
    print("target solid; forced cells and exact pair intersections:",U_)
    x=(k(161,500),k(83,125))
    y0,y1=f(0,x),f(1,x)
    xs=[x,inv(2,y0),inv(2,y1)]; ys=[y0,y1]; r=k(1,1000)
    assert separate(xs,r) and separate(ys,r)
    assert all(has_disk(S,z,r) for z in xs)
    assert all(has_disk(T,z,r) for z in ys)
    expect=((1,1,0),(0,0,1),(0,0,1))
    for i,z in enumerate(xs):
        for j,ok in enumerate(expect[i]):
            v=f(j,z)
            assert has_disk(T,v,r) if ok else misses_disk(T,v,r)
    assert f(2,xs[1])==y0 and f(2,xs[2])==y1
    print("three disjoint source disks of radius 1/1000: exactly two target disks")
