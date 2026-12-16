#!/usr/bin/env python3
"""Count a proven generic proper-nondiscrete upper list from its rational period gap."""
from math import isqrt
import sys
q,num=map(int,sys.argv[1:]) if len(sys.argv)==3 else (16777216,27963)
hi=(9*q*q-1)//(num*num)
pairs=entries=0
for j in range(1,isqrt(hi)+1):
    for y in range(1 if j%2 else 2,(j-1)//3+1,2):
        D=j*j+3*y*y
        if D>hi: break
        k=isqrt(isqrt((D*D-1)//12))
        if k: pairs+=1;entries+=k
print("max_D unsigned_pairs unsigned_entries signed_entries",hi,pairs,entries,2*entries)
