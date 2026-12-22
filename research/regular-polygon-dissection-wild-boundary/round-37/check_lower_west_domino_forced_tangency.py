"""R37: a sole adjacent corner with a non-tangent lower ray and a
lower-color west domino forces the other true incident tangent.
Both finite integers-only angular certificates run by default."""
from itertools import product
import sys
import warnings
import numpy as np
from scipy.optimize import linprog,OptimizeWarning
import check_remote_zero_corner_bad_segments as m
F=m.F;H=m.H;m.M0=m.M1=1
z=m.z;o=m.one
e1=m.vt(o,z);e2=m.vt(z,o)
def plus(x,y):return m.add(x,y)
def minus(x,y):return m.add(x,y,-1)
def mat(q,sg,mode):
 da=m.Rmat(0,1);dk=m.Rmat(q,sg)
 P=m.vt(m.elt(0),m.elt(1));de=m.vt(m.elt(2),m.elt(3));s=m.elt(4);z1=m.elt(5)
 def f0(X):return minus(m.rot(X,da,1),de)
 def ir(X):return m.rot(plus(X,de),da,1,True)
 def f1(X):return m.rot(minus(X,P),dk,2)
 def gr(X):return plus(P,m.rot(X,dk,2,True))
 def box(l,X):return [F*x for x in m.box((f0 if l==0 else f1)(X))]
 p=m.vt(m.elt(6),z);P2=gr(e2);L1=gr(m.vt(s,z))
 X=ir(e1);T=ir(m.vt(o,o-s));Y=ir(m.vt(o-z1,z))
 R=[]
 for x in [m.V,P,P2,p]:R+=box(0,x)
 for x in [P,P2,X,T,Y,L1]:R+=m.host(x)
 for x in [m.K,p,X,T,Y]:R+=box(1,x)
 for x,k in [(T,1),(Y,0)]:
  eq=m.host(x)[k];R+=[eq,-eq]
 if mode=='base':
  eq=F*f1(m.K)[1:2];R+=[eq,-eq]
  u=m.rot(e1,dk,2,True);eq=F*u[1:2];R+=[eq,-eq]
 else:R+=box(0,L1)
 return m.encode(R)
L=np.array([-13,0,-48,-48,0,0,-13]);U=np.array([13,22,48,48,16,16,13])
W=np.array([1,2,3,3,1,1,1]);weights=np.outer([1,2,1],[1,2,1])/16.
def check(q,sg,mode):
 A=mat(q,sg,mode);cnt=[0,0,0]
 def work(A,k,l,b,c):
  d=k+l;cnt[0]+=1;cnt[1]=max(cnt[1],d)
  mid=np.einsum('rijk,ij->rk',A,weights)/H
  lp=linprog([0]*7+[1],A_ub=np.c_[mid[:,:7],-np.ones(len(mid))],b_ub=-mid[:,7],bounds=list(zip(L/16,U/16))+[(None,None)],method='highs',options={'threads':1})
  if lp.success and lp.fun>1e-8:
   ww=np.maximum(0,np.rint(-lp.ineqlin.marginals*1000000))
   if np.isfinite(ww).all() and ww.max()<=1000020:
    w=ww.astype(np.int64);i=w>0;wt=sum(int(v) for v in w[i])
    if 0<wt<=1000020:
     v=np.einsum('a,aijk->ijk',w[i],A[i]);Y=v[:,:,:7];ex=np.where(Y>=0,L,U)
     mn=v[:,:,7]+((Y//16)*ex+((Y%16)*ex)//16).sum(axis=2)
     if mn.min()>wt*(2+2*k+2*l)*(1+int(W.sum())):cnt[2]+=1;return
  if d>=24:raise RuntimeError((q,sg,b,k,c,l))
  dim=1 if k<=l else 2
  aa,bb=m.split(A,dim)
  if dim==1:work(aa,k+1,l,2*b,c);work(bb,k+1,l,2*b+1,c)
  else:work(aa,k,l+1,b,2*c);work(bb,k,l+1,b,2*c+1)
 work(A,0,0,0,0);assert cnt[0]==2*cnt[2]-1;return q,sg,mode,cnt
if __name__=='__main__':
 warnings.filterwarnings('ignore',category=OptimizeWarning)
 for mode in ['strong','base']:
  for q,sg in product(range(4),[-1,1]):print(check(q,sg,mode),flush=True)
