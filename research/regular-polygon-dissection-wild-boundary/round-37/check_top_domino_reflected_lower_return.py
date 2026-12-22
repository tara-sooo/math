"""Lower nonremote: a reflected top domino with a tenth of the west
edge cannot keep the twice-transported whole bar out of its own forced
open cap. Five exhaustive separating alternatives; integer proofs only."""
from itertools import product
import sys
import warnings
import numpy as np
from scipy.optimize import linprog,OptimizeWarning
import check_remote_zero_corner_bad_segments as m
F=m.F;H=m.H;m.M0=m.M1=2
z=m.z;o=m.one
e1=m.vt(o,z);e2=m.vt(z,o)
def plus(x,y):return m.add(x,y)
def minus(x,y):return m.add(x,y,-1)
def mat(q,side):
 # target coordinates as seen by the material with the top domino:
 # P = inverse upper-left; u points right, n points DOWN.
 da=m.Rmat(0,1);dk=m.Rmat(q,-1)
 P=m.vt(m.elt(0),m.elt(1));de=m.vt(m.elt(2),m.elt(3));s=m.elt(4);zz=m.elt(5);rho=m.elt(6)
 def f0(X):return minus(m.rot(X,da,1),de)
 def ir(X):return m.rot(plus(X,de),da,1,True)
 BOTH=m.vt(o,o);Y1=m.vt(z,o)
 def fn(X):return minus(BOTH,f0(X)[::-1])
 def rn(X):return ir(minus(BOTH,X[::-1]))
 def f1(X):return m.rot(minus(X,P),dk,2)
 def gr(X):return plus(P,m.rot(X,dk,2,True))
 def flip(X):
  ss=X.copy();ss[1]*=-1;return plus(ss,Y1)
 def gn(X):return gr(flip(X))
 def fz(X):return flip(f1(X))
 def box(l,X):return [F*x for x in m.box((f0 if l==0 else f1)(X))]
 P2=gr(e1);Qe=gr(m.vt(z,m.elt(x=F//10)))
 X=ir(e1);T=ir(m.vt(o,o-s));E=ir(m.vt(o-zz,z));Rr=ir(m.vt(rho,z))
 R=box(0,m.V)
 for x in [P,P2,Qe]:R+=box(0,x)+m.host(x)
 for x in [X,T,E,Rr]:R+=m.host(x)
 for x in [m.K,X,T,E]:R+=box(1,x)
 for x,ix in [(T,1),(E,0),(Rr,1)]:
  eq=m.host(x)[ix];R+=[eq,-eq]
 R.append(-F*m.scalar(s[None,None,None,:],39*F//100))
 sa=m.rot(e1,da,1,True)[1:2];R += [F*m.scalar(sa,F//2), -F*m.scalar(sa,42*F//100)]
 if side<3: # miss the open cap by a supporting half-plane of the cap
  for xx in [P,P2]:
   v0=gn(fn(xx));rows=[F*f0(v0)[1:2],m.host(v0)[0],m.host(v0)[1]]
   R.append(-rows[side])
 else: # all cap corners to one side of the line of the double-transferred bar
  for vv in [m.K,E,Rr]:
   # local z-slot ordinate equals zero just on the top-domino line
   eq=F*f1(rn(fz(vv)))[1:2]
   R.append(eq if side==3 else -eq)
 return m.encode(R)
L=np.array([-13,0,-48,-48,0,0,0]);U=np.array([13,22,48,48,16,16,32])
W=np.array([1,2,3,3,1,1,2]);weights=np.outer([1,4,6,4,1],[1,4,6,4,1])/256.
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
     if mn.min()>wt*(2+4*k+4*l)*(1+int(W.sum())):cnt[2]+=1;return
  if d>=24:raise RuntimeError((q,sg,b,k,c,l))
  dim=1 if k<=l else 2
  aa,bb=m.split(A,dim)
  if dim==1:work(aa,k+1,l,2*b,c);work(bb,k+1,l,2*b+1,c)
  else:work(aa,k,l+1,b,2*c);work(bb,k,l+1,b,2*c+1)
 work(A,0,0,0,0);assert cnt[0]==2*cnt[2]-1;return q,sg,cnt
if __name__=='__main__':
 warnings.filterwarnings('ignore',category=OptimizeWarning)
 from multiprocessing import Pool
 def run(t):return check(*t)
 with Pool(3) as po:
  for xx in po.imap_unordered(run,product(range(4),range(5))):print(xx,flush=True)
