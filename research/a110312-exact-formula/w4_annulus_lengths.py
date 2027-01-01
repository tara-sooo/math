"""Rational free variables, exterior area cofactors and finite-dihedral tests on surviving 1-annuli."""
from collections import Counter
from fractions import Fraction as F
from itertools import combinations
from functools import lru_cache
import sys
@lru_cache(None)
def data(side,mate):
 pp=[(i,j)for i,j in enumerate(mate) if i<j];n=len(pp)
 M=[[F((side[i]==k)+(side[j]==k)) for i,j in pp]+[F(k<8),F(k>=8)] for k in range(12)]
 piv=[];r=0
 for j in range(n):
  k=next((i for i in range(r,12)if M[i][j]),None)
  if k is None:continue
  M[r],M[k]=M[k],M[r];p=M[r][j];M[r]=[x/p for x in M[r]]
  for i in range(12):
   p=M[i][j]
   if i!=r and p:M[i]=[x-p*y for x,y in zip(M[i],M[r])]
  piv.append(j);r+=1
 assert all(not any(row) for row in M[r:])
 free=[j for j in range(n) if j not in piv];v=[None]*n
 for i,j in enumerate(piv):v[j]=(M[i][-2],M[i][-1])+tuple(-M[i][k] for k in free)
 for i,j in enumerate(free):v[j]=(F(0),F(0))+tuple(F(t==i) for t in range(len(free)))
 lens=[None]*16
 for (i,j),z in zip(pp,v):lens[i]=lens[j]=z
 KK=[Counter(),Counter()];J=list(combinations(range(2+len(free)),2))
 for i,j in combinations(range(16),2):
  if side[i]!=side[j]:continue
  for x,y in J:KK[side[i]>=8][x,y]+=lens[i][x]*lens[j][y]-lens[i][y]*lens[j][x]
 return (r,tuple(sorted(set(v))),J,KK)

def run(rows,verbose=False):
 C=Counter();T=Counter();A=Counter();W=Counter();core=Counter();exact=Counter();Y=Counter();K=Counter()
 for line in rows:
  if not line.startswith('A '):continue
  f=line.split();he,rf,e,d,mask=map(int,f[1:6]);ss,mm,bt=zip(*(tuple(map(int,z.split(':')))for z in f[6:]))
  r,lens,J,kk=data(ss,mm);sign=1-2*next(bt[i]for i in range(he)if mm[i]>=he)
  h=tuple((sign*kk[1][k]-kk[0][k])/4 for k in J)
  h0=h[0];fixed=not any(h[1:]);numer=-h0*h0-2;neg=numer*numer<8 # D' + h0^2 < 0
  C[rf,e,d,r]+=1;core[rf,d>1,r]+=1
  A[rf,e,d,r,fixed,h0 if fixed else None]+=1
  W[rf,e,d,r,h if not rf else None]+=1
  if r==8:Y[rf,d>1,lens]+=1
  if not rf and d>1 and fixed and neg:T[e,d,r,h0]+=1
  if not rf and d>1:K[e,d,r,fixed,neg]+=1
 print('ranks',sorted(core.items()));print('C-rank',sorted((k,v) for k,v in C.items() if not k[0]));print('finite-dihedral kills',sorted(T.items()),'total=',sum(T.values()));print('finite-dihedral all',sorted(K.items()));print('unique alphabets',len(Y));
 for k,v in sorted(Y.items(),key=lambda z:-z[1]):print('alphabet',k,v)
 if verbose: print('class counts', sorted(A.items(),key=str))
if __name__=='__main__':run(open(sys.argv[1]),'--full' in sys.argv)
