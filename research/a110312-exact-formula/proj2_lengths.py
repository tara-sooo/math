"""Tip-free projective residual: independent rational right-hand sides 1 and L."""
import sys
from fractions import Fraction as F
from collections import Counter
from w4_multiboundary_replay import solve
D=Counter()
for l in sys.stdin:
 if not l.startswith('L '):continue
 a,rest=l.split('|');_,h,s,g=a.split();addr=[];k=-1
 for ch in h+s:
  if ch=='T':k+=1
  addr.append(k)
 pp=[tuple(map(int,z.split(':')))for z in rest.split()]
 A=tuple(tuple(int(k==addr[i])+int(k==addr[j])for i,j,b in pp)for k in range(12))
 v=solve(A);vs=tuple(sorted(set(v)))
 D[int(g),h,s,vs]+=1
x=((-1,1),(F(-1,2),F(1,2)),(1,0));y=((-1,1),(F(1,2),0),(1,0))
assert D==Counter({(4,'TTTTTTTT','TAFTAFTFTF',x):96,(2,'TTTTTTTT','TAFTFTAFTF',x):32,
 (4,'TTTTTTTT','TAFTFTAFTF',x):32,(2,'TATTATTTTT','TFTFTFTF',y):16,(2,'TATTTTATTT','TFTFTFTF',y):16})
for k,n in sorted(D.items()):print(*k,n)
