"""Formal wedge correction for every no-cross, one-annulus exterior profile."""
from fractions import Fraction as F
from functools import lru_cache
from collections import Counter
from itertools import combinations
from math import gcd
from pathlib import Path
import sys
@lru_cache(None)
def correction(side,pairs,n):
 m=len(pairs);A=[[F((side[i]==k)+(side[j]==k)) for i,j in pairs]+[F(1)]for k in range(n)];piv=[];r=0
 for j in range(m):
  i=next((i for i in range(r,n)if A[i][j]),None)
  if i is None:continue
  A[r],A[i]=A[i],A[r];p=A[r][j];A[r]=[x/p for x in A[r]]
  for i in range(n):
   if i!=r and A[i][j]:p=A[i][j];A[i]=[x-p*y for x,y in zip(A[i],A[r])]
  piv.append(j);r+=1
 assert all(not any(row)for row in A[r:]);free=[j for j in range(m)if j not in piv];v=[None]*m;ls=[None]*len(side)
 for i,j in enumerate(piv):v[j]=(A[i][-1],)+tuple(-A[i][j] for j in free)
 for i,j in enumerate(free):v[j]=(F(0),)+tuple(F(t==i)for t in range(len(free)))
 for (i,j),z in zip(pairs,v):ls[i]=ls[j]=z
 coeff=tuple(sum(ls[i][a]*ls[j][b]-ls[i][b]*ls[j][a] for i,j in combinations(range(len(side)),2)if side[i]==side[j]) for a,b in combinations(range(1+len(free)),2));return coeff

def run(rows):
 C=Counter();G=Counter()
 for line in rows:
  if not line.startswith('N '):continue
  v=line.split();he,d=map(int,v[1:3]);s,m,b=zip(*(tuple(map(int,q.split(':')))for q in v[3:]));v0=[]
  for start,end,n,k in [(0,he,8,0),(he,16,4,8)]:
   side=tuple(z-k for z in s[start:end]);pp=tuple((i-start,m[i]-start)for i in range(start,end)if i<m[i]);rf=any(not b[start+i]for i,j in pp);form=correction(side,pp,n);v0.append((rf,not any(form)))
  (rh,zh),(rs,zs)=v0
  if rh and rs:continue
  ok=(zs if rh else zh if rs else(zh or zs));C[rh,rs,ok]+=1
 print(sorted(C.items()),'pass=',sum(n for (h,s,k),n in C.items()if k))
if __name__=='__main__':
 if len(sys.argv)>1:run(open(sys.argv[1]))
 else:
  s=Path('w4_nonnegative.cpp').read_text();a='if(!c&&ft[i]!=ft[j])continue;';b='out[{nc>0,a,b,rf,e,ord,wsq}]++;return;';assert s.count(a)==s.count(b)==1
  print(s.replace(a,'if(c)continue;'+a).replace(b,'if(a==1&&b==0){cout<<"N "<<he<<" "<<ord;for(int i=0;i<16;i++) cout<<" "<<sd[i]<<":"<<mm[i]<<":"<<bit[i];cout<<"\\n";} '+b))
