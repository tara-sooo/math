"""Exclude all direct rotations in the single-far-corner separated-domino branch.
Uses the adjacent file check_remote_zero_corner_bad_segments.py, 1da37ddf.
No root may survive; SciPy proposes multipliers only. Optional five integer
arguments select one (order, exponent, far-axis swap, k quadrant, k sign).
"""
from itertools import product
from math import comb
from fractions import Fraction as Fr
import sys
import warnings
import numpy as np
from scipy.optimize import linprog,OptimizeWarning
import check_remote_zero_corner_bad_segments as m
F=m.F;H=m.H;m.M0=m.M1=1
z=m.z;one=m.one
p=m.vt(m.elt(0),z);pj=m.vt(m.elt(1),m.elt(2));pk=m.vt(m.elt(3),m.elt(4));ones=m.vt(one,one)
def plus(x,y):return m.add(x,y)
def minus(x,y):return m.add(x,y,-1)
def constrot(n,l):
 if n==2:cs,sn=-1,0
 elif n==3:cs,sn=Fr(-1,2),(1 if l==1 else -1)*Fr(m.SF,2*F)
 else:cs,sn=0,1 if l==1 else -1
 return np.array([[cs,-sn],[sn,cs]],dtype=object)
def lin(M,x):return np.einsum('ij,jabl->iabl',M,x)
def blocks(n,l,e,q,sg):
 assert (n,l) in [(2,1),(3,1),(3,2),(4,1),(4,3)] and e in (0,1) and q in range(4) and sg in (-1,1)
 T=constrot(n,l);di=m.Rmat(e,1 if e==0 else -1);dk=m.Rmat(q,sg)
 def g(x):return plus(pj,lin(T,minus(x,p)))
 def phi(label,x):
  if label==0:return minus(ones,m.rot(minus(x,p),di,1))
  if label==1:return minus(ones,m.rot(lin(T.T,minus(x,pj)),di,1))
  return m.rot(minus(x,pk),dk,2)
 def inQ(label,x):return [F*v for v in m.box(phi(label,x))]
 e0=m.vt(one,z);ke=plus(pk,m.rot(e0,dk,2,True));jd=plus(pj,lin(T,m.rot(e0,di,1,True)))
 R=[v for x in [m.V,p,pj,pk,ke] for v in inQ(0,x)]
 for x in [p,pj,pk,ke,jd]:R+=m.host(x)
 for ll,pts in [(1,[m.J,p]),(2,[m.K,p])]:
  for x in pts:R+=inQ(ll,x)
 dirs=[(0,m.V,[(-F//2,-m.SF//2),(F//2,-m.SF//2)],9,100),(1,m.J,[(F,0),(F//2,m.SF//2)],1,5),(2,m.K,[(-F,0),(-F//2,m.SF//2)],1,5)]
 for label,v,ds,nn,dd in dirs:
  for a,b in ds:R+=inQ(label,plus(v,m.vt(m.elt(x=a*nn//dd),m.elt(x=b*nn//dd))))
 xx=p
 for _ in range(n):
  R+=inQ(0,xx)+m.host(xx)
  xx=g(xx)
 x0,x1=g(pk),g(ke)
 R+=m.host(x0)+m.host(x1)
 groups=[m.encode(R)]
 if n==2:
  groups.append(m.encode(inQ(0,x0)+inQ(0,x1)))
  for hrow in (0,2): # y=0, or -sqrt(3)x+y=h (incident to source J)
   norm_k=m.rot(m.vt(z,one),dk,2,True)
   guard=-np.einsum('i,iabl->abl',m.HOST[hrow],norm_k)[None,:,:,:] # support escape requires inward normal dot n_k <=0
   cs=[guard]
   for x in [x0,x1]:
    v=m.host(x)[hrow];cs += [v,-v]
   groups.append(m.encode(cs))
 return np.concatenate(groups),[np.arange(sum(len(Hh) for Hh in groups[:j]),sum(len(Hh) for Hh in groups[:j+1])) for j in range(len(groups))]
LO=np.array([-13,-13,0,-13,0,0,0]);HI=np.array([13,13,22,13,22,0,0]);W=np.array([1,1,2,1,2,0,0])
weights=np.outer([1,2,1],[1,2,1])/16.
def check(x):
 n,l,e,q,sg=x;A,ids=blocks(*x);counts=[0,0,0]
 def visit(A,k,l,b,c,pending):
  d=k+l;counts[0]+=1;counts[1]=max(counts[1],d)
  mid=np.einsum('rijk,ij->rk',A,weights)/H
  def ex(gs):
   ii=np.concatenate([ids[j] for j in gs]);R=mid[ii];r=linprog([0]*7+[1],A_ub=np.c_[R[:,:7],-np.ones(len(ii))],b_ub=-R[:,7],bounds=list(zip(LO/16,HI/16))+[(None,None)],method='highs',options={'threads':1})
   if not r.success or r.fun<1e-8:return False
   lw=np.maximum(0,np.rint(-r.ineqlin.marginals*1000000))
   if not np.isfinite(lw).all() or lw.max()>1000020:return False
   lw=lw.astype(np.int64);sel=lw>0;wt=sum(int(v) for v in lw[sel])
   if wt==0 or wt>1000020:return False
   R=np.einsum('a,aijk->ijk',lw[sel],A[ii[sel]])
   Y=R[:,:,:7];ends=np.where(Y>=0,LO,HI)
   low=R[:,:,7]+((Y//16)*ends+((Y%16)*ends)//16).sum(axis=2)
   return low.min()>wt*(2+2*k+2*l)*(1+int(W.sum()))
  if ex([0]):counts[2]+=1;return
  if n==2 and d>=4:
   pending=[j for j in pending if not ex([0,j])]
   if not pending:counts[2]+=1;return
  if d>=24:raise RuntimeError((x,b,k,c,l,pending))
  axis=1 if k<=l else 2
  a,bh=m.split(A,axis)
  if axis==1:
   visit(a,k+1,l,2*b,c,pending);visit(bh,k+1,l,2*b+1,c,pending)
  else:
   visit(a,k,l+1,b,2*c,pending);visit(bh,k,l+1,b,2*c+1,pending)
 visit(A,0,0,0,0,[1,2,3] if n==2 else [])
 assert counts[0]==2*counts[2]-1
 return x,counts
if __name__=='__main__':
 from multiprocessing import Pool
 warnings.filterwarnings('ignore',category=OptimizeWarning)
 xs=[(n,l,e,q,sg) for n,l in [(2,1),(3,1),(3,2),(4,1),(4,3)] for e,q,sg in product(range(2),range(4),[-1,1])]
 if len(sys.argv)==6:print(check(tuple(map(int,sys.argv[1:]))))
 else:
  with Pool(3) as pp:res=list(pp.imap_unordered(check,xs))
  for nn,ll in [(2,1),(3,1),(3,2),(4,1),(4,3)]:
   Z=[v for x,v in res if x[:2]==(nn,ll)]
   print(nn,ll,len(Z),sum(v[0] for v in Z),sum(v[2] for v in Z),max(v[1] for v in Z),flush=True)
