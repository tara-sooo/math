#!/usr/bin/env python3
"""Exact compressed necessary list, Round 06; Python >=3.8.
Write a CSV whose rows specify all unsigned geometries; never assert feasibility.
Usage: python enumerate_vertical.py [output.csv]
"""
from math import isqrt
from fractions import Fraction
from collections import defaultdict
import csv
import sys

D_TRI=40
D_HEX=2000

def fourth(n):
    assert n>=0
    return isqrt(isqrt(n))

# For each row tuple (family, first, second_min, second_max, step, ...),
# the second variable is Y for generic hex, k for triangle and endpoints.
# Generic hex: J=first, Y in [lo,hi] step2; D=J*J+3*Y*Y;
# d^2=9/D, cos(theta)=J/sqrt(D), sin(theta)=sqrt(3)*Y/sqrt(D);
# k=1..fourth((D*D-1)//12). Endpoint and triangle formulas in paper.
# Hex vertex-up endpoint: X=first/den, d=1/X, k range.
# Hex horizontal-side endpoint: X=first/4, d=2*sqrt(3)/first.
def rows():
    for N in range(1,isqrt((3*D_TRI**2-1)//4)+1):
        k=fourth((N**4-1)//3)
        if k:
            yield ('triangle',N,1,1,k,1,1,k)
    xs=set()
    for m in range(1,5):
        for n in range(1,(3*m*D_HEX-1)//2+1):
            X=Fraction(2*n,3*m)
            if X<D_HEX:
                xs.add(X)
    for X in sorted(xs):
        P,Q=X.numerator,X.denominator
        k=fourth((27*P**4-1)//(4*Q**4))
        if k:
            yield ('hex-vertex-up',P,Q,1,k,1,1,k)
    for N in range(1,isqrt(12*D_HEX**2-1)+1):
        k=fourth((3*N**4-1)//64)
        if k:
            yield ('hex-side-horizontal',N,1,1,k,1,1,k)
    M=9*D_HEX**2-1
    for J in range(1,isqrt(M)+1):
        lo=1 if J%2 else 2
        hi=min((J-1)//3,isqrt((M-J*J)//3))
        hi-= (hi-lo)%2
        if hi<lo: continue
        count=total=0
        # omit rows/values with kmax=0. kmax is nondecreasing in Y.
        while lo<=hi and fourth(((J*J+3*lo*lo)**2-1)//12)==0: lo+=2
        if lo>hi: continue
        for Y in range(lo,hi+1,2):
            D=J*J+3*Y*Y
            k=fourth((D*D-1)//12)
            assert k>=1
            count+=1;total+=k
        yield ('hex-generic',J,1,lo,hi,2,count,total)

if __name__=='__main__':
    out=sys.argv[1] if len(sys.argv)>1 else 'vertical_candidates.csv'
    stats=defaultdict(lambda:[0,0,0])
    with open(out,'w',newline='') as f:
        w=csv.writer(f,lineterminator='\n')
        w.writerow(['family','first','den','second_min','second_max','step','period_parent_orientation_count','unsigned_full_geometry_count'])
        for row in rows():
            w.writerow(row)
            s=stats[row[0]];s[0]+=1;s[1]+=row[-2];s[2]+=row[-1]
    for k,v in stats.items():print(k,*v)
    print('total',*(sum(v[i] for v in stats.values()) for i in range(3)))
