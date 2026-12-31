"""Arithmetic for the short PT strip. Elements have a positive common
denominator and a sparse integer numerator indexed by masks in the tower
sqrt(2), sqrt(3), sqrt(5), q=sqrt(5-2sqrt(5)), 5s, 20u. The last two
scales make the structure constants integers.
"""
from functools import lru_cache
from math import gcd,isqrt
from collections import defaultdict

SQ=({0:2},{0:3},{0:5},{0:5,4:-2},{8:60},{0:400,8:-300,12:-60})


@lru_cache(None)
def basis(i,j):
    common=i&j
    if not common:
        return ((i^j,1),)
    n=common.bit_length()-1
    out=defaultdict(int)
    for a,b in basis(i^(1<<n),j^(1<<n)):
        for k,c in SQ[n].items():
            for h,t in basis(a,k):
                out[h]+=b*c*t
    return tuple((a,b) for a,b in out.items() if b)


def normalized(d,p):
    v=tuple(sorted((i,w) for i,w in p.items() if w))
    g=gcd(d,*(w for _,w in v))
    if d<0:
        g=-g
    return K(d//g,tuple((i,w//g) for i,w in v))


class K(tuple):
    def __new__(cls,d,p):
        return tuple.__new__(cls,(d,p))

    def __bool__(a):
        return bool(a[1])

    def __neg__(a):
        return K(a[0],tuple((i,-w) for i,w in a[1]))

    def __add__(a,b):
        b=number(b)
        if not a:return b
        if not b:return a
        d,e=a[0],b[0]
        k=gcd(d,e)
        p={i:w*(e//k) for i,w in a[1]}
        for i,w in b[1]:
            p[i]=p.get(i,0)+w*(d//k)
        return normalized(d*(e//k),p)

    __radd__=__add__
    def __sub__(a,b):return a+-b
    def __rsub__(a,b):return b+-a

    def __mul__(a,b):
        b=number(b)
        if not a or not b:return ZERO
        p=defaultdict(int)
        for i,x in a[1]:
            for j,y in b[1]:
                t=x*y
                if not i&j:
                    p[i^j]+=t
                else:
                    for k,r in basis(i,j):
                        p[k]+=t*r
        return normalized(a[0]*b[0],p)

    __rmul__=__mul__

    @lru_cache(4096)
    def inv(a):
        assert a
        k=a[1][-1][0].bit_length()
        if not k:
            w=a[1][0][1]
            return K(abs(w),((0,a[0] if w>0 else -a[0]),))
        g=K(a[0],tuple((i,-w if i>>(k-1) else w) for i,w in a[1]))
        return g*(a*g).inv()

    def __truediv__(a,b):return a*number(b).inv()
    def __rtruediv__(a,b):return b*a.inv()

    @lru_cache(80000)
    def sign(a):
        if not a:return 0
        lo=sum(w*bounds[i][0 if w>0 else 1] for i,w in a[1])
        hi=sum(w*bounds[i][1 if w>0 else 0] for i,w in a[1])
        assert lo>0 or hi<0
        return 1 if lo>0 else -1

    def __lt__(a,b):return (a-b).sign()<0
    def __gt__(a,b):return (a-b).sign()>0
    def __float__(a):return sum(w*bounds[i][0] for i,w in a[1])/(SCALE*a[0])

    def mod(a,p,images):
        return sum(w*images[i] for i,w in a[1])*pow(a[0],-1,p)%p


def number(x):
    if type(x) is int:
        return K(1,((0,x),)) if x else ZERO
    assert isinstance(x,K)
    return x


ZERO=K(1,())
ONE=number(1)
SCALE=10**96
bounds=[(SCALE,SCALE)]
for rel in SQ:
    a=sum(w*bounds[i][0 if w>0 else 1] for i,w in rel.items())
    b=sum(w*bounds[i][1 if w>0 else 0] for i,w in rel.items())
    lo,hi=isqrt(a*SCALE),isqrt(b*SCALE)+1
    bounds.extend([(x*lo//SCALE,-(-y*hi//SCALE)) for x,y in bounds])
r2,r3,r5,q,s5,u20=(K(1,((1<<i,1),)) for i in range(6))
s=s5/5
t=s*(3+r5)*q/4
u=u20/20
assert t*t==3*(5+r5)*q/10
assert u*u==1-t*t/2


def embeddings(p):
    roots={x*x%p:x for x in range(1,p)}
    def extend(images,k):
        if k==len(SQ):
            yield images
            return
        v=sum(w*images[i] for i,w in SQ[k].items())%p
        if v in roots:
            for x in (roots[v],p-roots[v]):
                yield from extend(images+[a*x%p for a in images],k+1)
    yield from extend([1],0)
