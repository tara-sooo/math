#!/usr/bin/env python3
"""Verify unit-area radial-gap lower bounds with rational intervals only."""
from fractions import Fraction as Q
from math import isqrt

def pt(x):
    return Q(x), Q(x)

def add(a,b):
    return a[0]+b[0], a[1]+b[1]

def neg(a):
    return -a[1], -a[0]

def sub(a,b):
    return add(a,neg(b))

def mul(a,b):
    products = [x*y for x in a for y in b]
    return min(products), max(products)

def div(a,b):
    assert b[0] > 0
    return mul(a,(1/b[1],1/b[0]))

def sq(a):
    return mul(a,a)

def root(a):
    # Exact outward enclosures at scale 10^12, using integer square root.
    N=10**12
    assert a[0]>=0
    return (Q(isqrt(int(a[0]*N*N)),N),
            Q(isqrt(int(a[1]*N*N))+1,N))

s3=root(pt(3))
# Per side count: circumradius interval, central M2 interval, central M4 interval.
data={
    3:(root(div(pt(4),mul(pt(3),s3))),div(pt(1),mul(pt(3),s3)),pt(Q(8,135))),
    4:(root(pt(Q(1,2))),pt(Q(1,6)),pt(Q(7,180))),
    6:(root(div(pt(2),mul(pt(3),s3))),div(pt(5),mul(pt(18),s3)),pt(Q(14,405))),
}

def lower_bound(m,n):
    rm,s,a=data[m]
    rn,t,b=data[n]
    d=sub(s,t)
    beta=add(sub(sub(a,mul(pt(2),sq(s))),sub(b,mul(pt(2),sq(t)))),sq(d))
    assert d[0]>0 and beta[0]>0
    B=add(rm,mul(pt(2),rn))
    K=mul(pt(2),add(rm,rn))
    L=add(add(sq(rm),sq(rn)),mul(mul(pt(2),rn),add(rm,rn)))
    other=div(add(L,mul(pt(2),t)),B)
    C_hi=max(K[1],other[1])
    return min(2*d[0],div(beta,sq(B))[0])/(4*C_hi)

if __name__=='__main__':
    for m,n,den in [(3,4,28000),(3,6,18000),(4,6,170000)]:
        lower=lower_bound(m,n)
        assert lower>Q(1,den)
        # Print a smaller certified decimal, obtained by integer floor only.
        scaled=10**12*lower
        scaled_floor=scaled.numerator//scaled.denominator
        print(f'{m}-{n}: epsilon_star > 1/{den}; '
              f'certified floor lower bound {scaled_floor}/10^12')
    print('All inequalities verified by exact rational intervals (no float inputs or decisions).')

