"""Exclude both nonremote marked dominoes opposing one another when the
only remote's sole actual square corner is adjacent and is shared by
two foreign owners. Two angle cells, five affine position variables.
Companion: check_remote_zero_corner_bad_segments.py (1da37ddf)."""
from itertools import product
import sys
import warnings
import numpy as np
from scipy.optimize import linprog,OptimizeWarning
import check_remote_zero_corner_bad_segments as m
F=m.F;H=m.H;m.M0=m.M1=1
z=m.z;o=m.one
p=m.vt(m.elt(0),z);P=m.vt(m.elt(1),m.elt(2));e1=m.vt(o,z);e2=m.vt(z,o)
t=m.elt(0)+m.elt(x=m.RF)
def plus(x,y):return m.add(x,y)
def minus(x,y):return m.add(x,y,-1)
def mat(q,sg,kind):
 da=m.Rmat(0,1);dk=m.Rmat(q,sg)
 lower=m.vt(m.elt(3),m.elt(4))  # lower bounds in the a,b frame
 def ip(X):return minus(m.rot(X,da,1),lower)
 def adj():return m.rot(plus(lower,e1 if kind==1 else e2),da,1,True)
 def kp(X):return m.rot(minus(X,P),dk,2)
 def Q(l,X):return [F*x for x in m.box((ip if l==0 else kp)(X))]
 # k-space is the unit square based at upper left, coordinates right and down.
 Pe=plus(P,m.rot(e1,dk,2,True));Pl=plus(P,m.rot(m.vt(z,o-t),dk,2,True))
 js=plus(p,e2)
 R=[v for x in [m.V,p,js,P,Pe,Pl] for v in Q(0,x)]
 for x in [p,js,P,Pe,Pl]:R+=m.host(x)
 for x in [p,m.K]:R+=Q(2,x)
 R+=m.host(adj())
 R +=[F*m.scalar(t[None,None,None,:],F),F*m.scalar(-t[None,None,None,:],-(577*F//1000))]
 return m.encode(R)
L=np.array([-13,-13,0,-48,-48,0,0]);U=np.array([13,13,22,48,48,0,0])
W=np.array([1,1,2,3,3,0,0]);weights=np.outer([1,2,1],[1,2,1])/16.
def check(q,sg,kind):
 A=mat(q,sg,kind);cnt=[0,0,0]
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
  if d>=24:raise RuntimeError((q,sg,kind,b,k,c,l))
  dim=1 if k<=l else 2
  aa,bb=m.split(A,dim)
  if dim==1:work(aa,k+1,l,2*b,c);work(bb,k+1,l,2*b+1,c)
  else:work(aa,k,l+1,b,2*c);work(bb,k,l+1,b,2*c+1)
 work(A,0,0,0,0);assert cnt[0]==2*cnt[2]-1;return q,sg,kind,cnt
if __name__=='__main__':
 warnings.filterwarnings('ignore',category=OptimizeWarning)
 for q,sg,kind in product(range(4),[-1,1],[1,2]):print(check(q,sg,kind),flush=True)
