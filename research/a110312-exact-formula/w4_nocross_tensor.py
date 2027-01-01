"""Rational bilinear/symmetric finite-axis area checks on no-cross torus profiles."""
from fractions import Fraction as Q
from collections import Counter
from functools import lru_cache
from w4_nocross_parity import cap
from w4_nocross_area import correction
import sys
# F=Q(sqrt2) values (a,b)
O=(Q(0),Q(0));I=(Q(1),Q(0));S=(Q(0),Q(1))
def add(p,q):return(p[0]+q[0],p[1]+q[1])
def neg(p):return(-p[0],-p[1])
def sub(p,q):return add(p,neg(q))
def mul(p,q):return(p[0]*q[0]+2*p[1]*q[1],p[0]*q[1]+p[1]*q[0])
def cm(z,w):a,b=z;c,d=w;return(sub(mul(a,c),mul(b,d)),add(mul(a,d),mul(b,c)))
def rank(A):
 A=[list(row)for row in A];r=0
 for j in range(len(A[0])):
  k=next((k for k in range(r,len(A))if A[k][j]),None)
  if k is None:continue
  A[k],A[r]=A[r],A[k];z=A[r][j];A[r]=[t/z for t in A[r]]
  for k in range(r+1,len(A)):
   if A[k][j]:k_=A[k][j];A[k]=[v-k_*t for v,t in zip(A[k],A[r])]
  r+=1
 return r
def lens(sd,pp,n):
 A=[[Q((sd[i]==k)+(sd[j]==k)) for i,j,b in pp]+[Q(1)]for k in range(n)];r=0;pi=[]
 for j in range(len(pp)):
  k=next((k for k in range(r,n)if A[k][j]),None)
  if k is None:continue
  A[k],A[r]=A[r],A[k];z=A[r][j];A[r]=[x/z for x in A[r]]
  for k in range(n):
   if k!=r and A[k][j]:u=A[k][j];A[k]=[v-u*t for v,t in zip(A[k],A[r])]
  pi.append(j);r+=1
 free=[j for j in range(len(pp))if j not in pi];v=[None]*len(pp);ls=[None]*len(sd)
 for k,j in enumerate(pi):v[j]=(A[k][-1],)+tuple(-A[k][z] for z in free)
 for k,j in enumerate(free):v[j]=(Q(0),)+tuple(Q(k==u)for u in range(len(free)))
 for (i,j,_),z in zip(pp,v):ls[i]=ls[j]=z
 return ls
def proj(j,k):
 # J-axis theta=pi*k/8. divide by cos(pi/8) when k odd, times unit eighth root always absorbed.
 z=(I,sub(I,S)) if k%2 else(I,O);root=((Q(0),Q(1,2)),(Q(0),Q(1,2)))
 for _ in range((j-k//2)%8):z=cm(z,root)
 return z
@lru_cache(None)
def tensor(sd,pp,k):
 ls=lens(sd,pp,8);n=2*len(ls[0]);A=[[Q(0)for i in range(n)]for j in range(n)];X=[Q(0)]*n;Y=[Q(0)]*n
 for j,l in zip(sd,ls):
  u,v=proj(j,k);dX=[a*b for a in l for b in u];dY=[a*b for a in l for b in v]
  for i in range(n):
   for j in range(n):A[i][j]+=X[i]*dY[j]-dX[i]*Y[j]
  X=[a+b for a,b in zip(X,dX)];Y=[a+b for a,b in zip(Y,dY)]
 return A
def det(A):return A[0][0]*A[1][1]-A[0][1]*A[1][0]
def restrict(A,s):
 n=len(A);P=[[Q(1),Q(0)],[Q(0),Q(1)],[Q(0),Q(s)],[Q(2*s),Q(0)]][:n]
 return [[sum(P[i][a]*A[i][j]*P[j][b]for i in range(n)for j in range(n))for b in range(2)]for a in range(2)]
def discr(A):return A[0][1]**2-4*A[0][0]*A[1][1] # only for polynomial matrix coefficient if sum Aij fi fj; use separate formula below
def check(rows):
 C=Counter();Z={};Sset=Counter()
 for l in rows:
  if not l.startswith('N '):continue
  v=l.split();he=int(v[1]);s,m,b=zip(*(tuple(map(int,q.split(':')))for q in v[3:]))
  res=[]
  for st,en,n,k in [(0,he,8,0),(he,16,4,8)]:
   sd=tuple(t-k for t in s[st:en]);pp=tuple((i-st,m[i]-st,b[i])for i in range(st,en)if i<m[i]);res.append((*cap(n,sd,pp),not any(correction(sd,tuple((i,j)for i,j,z in pp),n)),sd,pp))
  (rh,e,bh,gh,zh,sd,pp),(rs,es,bs,gs,zs,sdS,ppS)=res
  if not rh or rs or (e!=1 and (gh<4 or bh)) or zs:continue
  k=next((sd[i]+sd[j])%8 for i,j,b0 in pp if not b0)
  if e>4:continue
  A=tensor(sd,pp,k);sym=e==4
  B=[[u+v for u,v in zip(r,t)]for r,t in zip(A,zip(*A))]if sym else A
  a=rank(B);assert a!=2 or not any(u for i,row in enumerate(B)for j,u in enumerate(row)if i>=2 or j>=2);d0=det(restrict(B,0));dp=det(restrict(B,1));dm=det(restrict(B,-1));poly=(d0,(dp-dm)/2,(dp+dm)/2-d0)
  zz=(he,e,k%2,tuple(tuple(x for x in row)for row in B));C[zz]+=1
  z=(e,k%2,he,a,rank([row[:2]for row in B]),poly);Z[z]=Z.get(z,0)+1;Sset[sdS,ppS]+=1
 return C,Z,Sset
if __name__=='__main__':
 C,Z,Sset=check(open(sys.argv[1]))
 for z,n in sorted(Z.items()):print(z,n)
 print('S',Sset)

def square_form(sd,pp):
 ls=lens(sd,pp,4);W=2*len(ls[0]);p=[Q(0)]*W;A=[[Q(0)]*W for _ in p]
 for j,L in zip(sd,ls):
  h=j%2;sg=1 if j<2 else -1;v=[Q(0)]*W
  for k,l in enumerate(L):v[2*k+h]=sg*l
  for a in range(W):
   for b in range(a+1,W):A[a][b]+=(p[a]*v[b]-p[b]*v[a])/2
  p=[a+b for a,b in zip(p,v)]
 assert A[0][1]==1
 C=tuple((a,b,A[a][b])for a in range(W)for b in range(a+1,W)if A[a][b])
 h=next(h for h in(0,1)if all(h in(a,b)for a,b,v in C))
 assert all((a==0 and b==1)or((a+b)%2==0)for a,b,v in C)
 return h,C
if __name__=='__main__':
 for (sd,pp),n in Sset.items():print('Sform',n,square_form(sd,pp))
