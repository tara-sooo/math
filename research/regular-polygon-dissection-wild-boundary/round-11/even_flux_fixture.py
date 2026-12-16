#!/usr/bin/env python3
"""Exact all-phase check of one PERIODIC PROJECTED relaxation datum.
Requires SymPy. No use is made of machine floating point in a sign decision.
"""
from functools import lru_cache, cmp_to_key
from math import isqrt
from sympy import Rational as F, S, simplify, sqrt

scale=10**12

def mul(a,b):
    v=[x*y for x in a for y in b]
    return min(v),max(v)

def root(a):
    lo,hi=a
    assert lo>=0
    return F(isqrt(int(lo*scale*scale)),scale),F(isqrt(int(hi*scale*scale))+1,scale)

@lru_cache(None)
def enclose(x):
    if x.is_Rational:
        return x,x
    if x.is_Add:
        v=[enclose(t) for t in x.args]
        return sum(t[0] for t in v),sum(t[1] for t in v)
    if x.is_Mul:
        a=(S.One,S.One)
        for t in x.args:a=mul(a,enclose(t))
        return a
    if x.is_Pow:
        a=enclose(x.base)
        if x.exp in (F(1,2),F(-1,2)):
            a=root(a)
            if x.exp<0:
                assert a[0]>0
                a=(1/a[1],1/a[0])
            return a
        if x.exp.is_Integer:
            k=int(x.exp)
            if k<0:
                assert a[0]*a[1]>0
                a=(1/a[1],1/a[0]);k=-k
            b=(S.One,S.One)
            for _ in range(k):b=mul(b,a)
            return b
    raise ValueError(x)

@lru_cache(None)
def sg(x):
    x=simplify(x)
    if x==0:return 0
    l,h=enclose(x)
    if l>0:return 1
    if h<0:return -1
    raise ValueError(("cannot certify sign",x,l,h))

def mx(*v):return max(v,key=cmp_to_key(lambda a,b:sg(a-b)))
def mn(*v):return min(v,key=cmp_to_key(lambda a,b:sg(a-b)))
def ab(x):return mx(x,-x)
z=F(0)
A=3*sqrt(3)/2
d=p=F(3,2)
q=sqrt(A-p*p)
c, C, a = F(-1,16), F(1,32),F(-7,16)

def ps(y):
    h=sqrt(3)*mx(z,mn(F(1,2),1-ab(y-c)))
    return -h,h

def qs(y):
    Y=y-C
    return (mx((-A/2-p*Y)/q,(-A/2+q*Y)/p),
            mn(( A/2-p*Y)/q,( A/2+q*Y)/p))

def w(r):
    return mx(z,r[1]-r[0])

hex_vertices=[c+F(t,2) for t in [-2,-1,1,2]]
square_vertices=[C+(e*p+s*q)/2 for e in [-1,1] for s in [-1,1]]
assert all(sg(d-ab(y))>0 for y in hex_vertices+square_vertices)
phase_points={z,d/2}
for y in hex_vertices+square_vertices:
    for n in [-1,0]:
        for eps in [-1,1]:
            t=simplify(eps*y-n*d)
            if sg(t)>=0 and sg(t-d/2)<=0:phase_points.add(t)
ts=sorted(phase_points,key=cmp_to_key(lambda x,y:sg(x-y)))
assert len(ts)==6

def flux(t):
    mass=[w(ps(y))+w(ps(-y))-w(qs(y))-w(qs(-y)) for y in (t-d,t)]
    assert sg(sum(mass))==0
    return mass[0]

def test_slacks(t):
    f=flux(t)
    l,r=ps(-t)
    L,R=qs(d-t)
    slacks=(w((l,r))+f,w((L,R))+f,R-l-a+f,r+a-L+f)
    return sg(f),tuple(map(sg,slacks))

res=[test_slacks(t) for t in ts]
for i,(f,ss) in enumerate(res):
    print(i,"flux",f,"slacks",*ss)
    assert f<=0 and f in (-1,0)
for i in range(len(ts)-1):
    f0,s0=res[i]
    f1,s1=res[i+1]
    if min(f0,f1)<0:
        assert min(s0+s1)>=0
print("all affine phase intervals pass level flux plus single-g overlap")
