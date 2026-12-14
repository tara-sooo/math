from fractions import Fraction as F
from math import isqrt, factorial, lcm
D=10**16

def ceildiv(x,y):return -((-x)//y)
class I:
    def __init__(self,a,b=None):
        a=F(a);b=a if b is None else F(b)
        self.lo=(a.numerator*D)//a.denominator
        self.hi=ceildiv(b.numerator*D,b.denominator)
    @classmethod
    def raw(cls,l,h):
        z=object.__new__(cls);z.lo,z.hi=l,h;return z
    @staticmethod
    def cv(x):return x if isinstance(x,I) else I(x)
    def __add__(self,x):
        x=I.cv(x);return I.raw(self.lo+x.lo,self.hi+x.hi)
    __radd__=__add__
    def __neg__(self):return I.raw(-self.hi,-self.lo)
    def __sub__(self,x):return self+-I.cv(x)
    def __rsub__(self,x):return I.cv(x)+-self
    def __mul__(self,x):
        x=I.cv(x);p=[a*b for a in (self.lo,self.hi) for b in (x.lo,x.hi)]
        return I.raw(min(p)//D,ceildiv(max(p),D))
    __rmul__=__mul__
    def __truediv__(self,x):
        x=I.cv(x);assert x.lo>0
        a=[F(v*D,w) for v in (self.lo,self.hi) for w in (x.lo,x.hi)]
        l,h=min(a),max(a);return I.raw(l.numerator//l.denominator,ceildiv(h.numerator,h.denominator))
    def sqrt(self):
        assert self.lo>=0
        return I.raw(isqrt(self.lo*D),isqrt(self.hi*D)+1)
    def expand(self,r):
        t=I(r).hi;return I.raw(self.lo-t,self.hi+t)
    def __repr__(self):return f'[{self.lo/D:.8f},{self.hi/D:.8f}]'

def atan_box(q):
    x=F(1,q);s=sum(((-1)**j*x**(2*j+1)/F(2*j+1) for j in range(40)),F(0))
    return I(s,s+x**81/81)
PI=16*atan_box(5)-4*atan_box(239)
assert PI.lo>3*D and PI.hi<315*D//100
# alternating Taylor bound through the term of degree 40 or 41; use 1/D outward bound
assert F(315,100)**41/factorial(41)<F(1,D)
def cs(q):
    q=(F(q)+1)%2-1;x=PI*I(q);xx=x*x
    c=I(1);s=x;a=I(1);b=x
    for j in range(1,21):
        a=-a*xx/((2*j-1)*(2*j));c=c+a
        b=-b*xx/((2*j)*(2*j+1));s=s+b
    return c.expand(F(1,D)),s.expand(F(1,D))
def add(a,b):return tuple(x+y for x,y in zip(a,b))
def sub(a,b):return tuple(x-y for x,y in zip(a,b))
def scale(a,t):return tuple(x*t for x in a)
def mat(M,x):return tuple(sum((a*b for a,b in zip(row,x)),I(0)) for row in M)
def trans(M):return tuple(zip(*M))
def regular(n):
    sn=cs(F(2,n))[1];r=(I(2)/(n*sn)).sqrt()
    return [scale(cs(F(2*j,n)),r) for j in range(n)]
def anchors(v):
    return [(I(0),I(0))]+v+[scale(add(a,b),F(1,2)) for a,b in zip(v,v[1:]+v[:1])]+[scale(a,F(1,2)) for a in v]
def cross(a,b):return a[0]*b[1]-a[1]*b[0]
def margins(p,v):return [cross(sub(b,a),sub(p,a)) for a,b in zip(v,v[1:]+v[:1])]
def yes(p,v):
    z=min(a.lo for a in margins(p,v));assert z>0;return z
def no(p,v):
    z=min(a.hi for a in margins(p,v));assert z<0;return -z
def build(m,n,tags,eps):
    S,T=regular(m),regular(n);a,b=anchors(S),anchors(T);L=lcm(m,n);gs=[]
    for sg,j,i,k in tags:
        th=F(1,2)+F(1,n)-sg*(F(1,2)+F(1,m))+F(j,L)
        c,s=cs(th);M=((c,-sg*s),(s,sg*c));t=sub(b[k],mat(M,a[i]))
        gs.append((tuple(tuple(z.expand(eps) for z in row) for row in M),tuple(z.expand(eps) for z in t)))
    return S,T,gs
def verify(tags,p,swap,eps):
    S,T,gs=build(3,5,tags,eps)
    if swap:
        S,T=T,S
        gs=[(trans(M),scale(mat(trans(M),t),-1)) for M,t in gs]
    p=tuple(I(x) for x in p);bounds=[yes(p,S)];ys=[]
    for k in (0,2):
        M,t=gs[k];y=add(mat(M,p),t);ys.append(y);bounds.append(yes(y,T))
        for j,(N,u) in enumerate(gs):
            if j!=k:bounds.append(no(mat(trans(N),sub(y,u)),S))
    assert any(a.hi<b.lo or b.hi<a.lo for a,b in zip(*ys))
    print('strict margin lower bound',min(bounds),'/10^16', 'ys',ys)
if __name__=='__main__':
    eps=F(1,100000)
    verify([(1,12,1,3),(1,17,4,3),(-1,5,8,14),(-1,13,9,15)],(F(-29,100),F(21,100)),True,eps)
    verify([(1,7,2,3),(1,16,1,8),(-1,22,3,5),(-1,27,4,4)],(F(-2,100),F(6,100)),False,eps)
