"""Exact secondary replay of Q3 leaf labels, Python standard library only."""
from collections import Counter
from fractions import Fraction as F
from functools import lru_cache
from math import gcd
from pathlib import Path
import sys

@lru_cache(None)
def solve(key):
 rows=[list(map(F,r))+[F(i<8),F(i>=8)] for i,r in enumerate(key)]
 n=len(key[0]); pivots=[]; r=0
 for c in range(n):
  piv=next((i for i in range(r,len(rows)) if rows[i][c]),None)
  if piv is None:continue
  rows[r],rows[piv]=rows[piv],rows[r]; t=rows[r][c];rows[r]=[x/t for x in rows[r]]
  for i,a in enumerate(rows):
   if i!=r and a[c]:
    t=a[c];rows[i]=[x-t*y for x,y in zip(a,rows[r])]
  pivots.append(c);r+=1
 assert r==n and all(not any(a) for a in rows[r:]),"unresolved or inconsistent side assignment"
 return tuple((rows[j][-2],rows[j][-1]) for j in range(r))

def run(lines):
 counts=Counter();alph=Counter();covered=0
 for row in lines:
  if not row.startswith('LABEL'):continue
  head,edges,ang=row.split('|'); _,w,b=head.split();w=int(w);b=int(b)
  E=[tuple(map(int,i.split(':')))for i in edges.split()]
  angles=tuple(sorted(8//gcd(8,int(v))for v in ang.split()))
  pairs=[(i,j)for i,(_,j,_)in enumerate(E)if i<j]
  assert len(E)==16 and len(pairs)==8
  assert all(E[j][1]==i and E[i][2]==E[j][2]for i,j in pairs)
  side=[z[0]for z in E]; cap=[j>=8 for j in side]
  key=tuple(tuple(int(side[i]==k)+int(side[j]==k) for i,j in pairs)for k in range(12))
  lengths=tuple(sorted(set(solve(key))));alph[b,w,lengths]+=1
  same=[(i,j)for i,j in pairs if cap[i]==cap[j]]
  cross=[(i,j)for i,j in pairs if cap[i]!=cap[j]];assert cross
  bits={E[i][2]for i,j in cross}
  preserve=all(E[i][2]==1 for i,j in same)and len(bits)==1
  e=0
  if preserve:
   sig=(-1)**next(iter(bits)); dir=[i if i<8 else 2*(i-8) for i in side]
   cr=[sig*dir[j]-dir[i]for i,j in cross]; g=8
   for v in [dir[j]-dir[i]+4 for i,j in same]+[k-cr[0]for k in cr]:g=gcd(g,v)
   e=8//g
  counts[b,w,e,angles]+=1;covered+=b==3
 print("visible e=0 denotes a visible reflection")
 for k,v in sorted(counts.items()):print(k,v)
 print("Side-length alphabet, each pair (a,b) means a+bL")
 for k,v in sorted(alph.items()):print(k,v)
 assert counts==Counter({(3,3,0,(2,4,4)):12,(2,4,0,(8,8)):384,
   (3,4,0,(2,4,4)):256,(3,4,4,(2,4,4)):32,(3,4,8,(2,4,4)):32})
 assert alph==Counter({(2,4,((-1,1),(1,0))):384,(3,4,((-2,1),(0,1),(1,0))):320,
   (3,3,((-1,1),(0,1),(F(1,2),0),(1,0))):12})
 assert covered==332
if __name__=='__main__':
 run(open(sys.argv[1]) if len(sys.argv)>1 else sys.stdin)
