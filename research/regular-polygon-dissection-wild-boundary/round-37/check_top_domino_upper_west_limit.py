"""Upper nonremote: a 0.9 western wing and the same compulsory bottom
mark cannot both lie in the true lens. Each row is backed by integer
Bernstein--Farkas inequalities on the whole angular box."""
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
def mat(q,sg):
 da=m.Rmat(0,1);dk=m.Rmat(q,sg)
 P=m.vt(m.elt(0),m.elt(1));de=m.vt(m.elt(2),m.elt(3));s=m.elt(4)
 def f0(X):return minus(m.rot(X,da,1),de)
 def ir(X):return m.rot(plus(X,de),da,1,True)
 def f1(X):return m.rot(minus(X,P),dk,2)
 def gr(X):return plus(P,m.rot(X,dk,2,True))
 def box(l,X):return [F*x for x in m.box((f0 if l==0 else f1)(X))]
 R=box(0,m.V)+box(1,m.J)
 for xx in [P,gr(m.vt(s,z)),gr(m.vt(z,m.elt(x=9*F//10)))]:R+=box(0,xx)+m.host(xx)
 X=ir(e1);T=ir(m.vt(o,o-s))
 R+=m.host(X)+m.host(T);eq=m.host(T)[1];R+=[eq,-eq]
 for ix,eqid in [(5,2),(6,0)]:
  xx=ir(m.vt(z,m.elt(ix)));R+=m.host(xx)+box(1,xx)
  eq=m.host(xx)[eqid];R+=[eq,-eq]
 R.append(-F*m.scalar(s[None,None,None,:],39*F//100))
 sa=m.rot(e1,da,1,True)[1:2]
 R += [F*m.scalar(sa,F//2), -F*m.scalar(sa,42*F//100)]
 return m.encode(R)
L=np.array([-13,0,-48,-48,0,0,0]);U=np.array([13,22,48,48,16,16,16])
W=np.array([1,2,3,3,1,1,1]);weights=np.outer([1,2,1],[1,2,1])/16.
def check(q,sg):
 A=mat(q,sg);cnt=[0,0,0]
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
 work(A,0,0,0,0);assert cnt[0]==2*cnt[2]-1;return q,sg,cnt
if __name__=='__main__':
 warnings.filterwarnings('ignore',category=OptimizeWarning)
 for q,sg in product(range(4),[-1,1]):print(check(q,sg),flush=True)
