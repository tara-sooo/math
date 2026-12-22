"""Exact angular cell check for the one-remote/zero-square-corner lane.
Default: genuine open gap + two covered segments. --words: omit the gap
and use three normalized inverse steps from the 3/4 point instead.
Examples: python check_remote_zero_corner_bad_segments.py [--words] [--jobs=3]
Optional final integer triple: quadrant of k, inward sign of k, frame of i.
SciPy is not a trusted oracle. Only integer Bernstein--Farkas bounds cut a box.
"""
import sys
from itertools import product
from math import comb,lcm,isqrt
import numpy as np
from scipy.optimize import linprog
DEEP='--words' in sys.argv
F=1<<18; H=1<<23
M0,M1=(4,3) if DEEP else (2,1)
# Integer floors of positive host constants times F.
def floorroot(pred):
 a,b=0,2*F
 while a+1<b:
  m=(a+b)//2
  if pred(m):a=m
  else:b=m
 return a
HF=floorroot(lambda m:m**4<=3*F**4)
RF=floorroot(lambda m:3*m**4<=F**4)
SF=isqrt(3*F*F)
def elt(i=None,x=0):
 v=np.zeros(8,dtype=object);v[-1]=x
 if i is not None:v[i]=F
 return v
z=elt();one=elt(x=F);t=elt(2);s0=elt(5);s1=elt(6)
def vt(x,y):return np.stack([x,y])[:,None,None,:]
P=vt(elt(0),elt(1));L=vt(elt(3),elt(4));V=vt(z,elt(x=HF));J=vt(elt(x=-RF),z);K=vt(elt(x=RF),z)
def E(w):return vt(t-elt(x=RF),w)
def denmul(v,axis):
 S=list(v.shape);S[axis]+=2
 new=np.zeros(S,dtype=object);ix=[slice(None)]*v.ndim
 ix[axis]=slice(None,-2);new[tuple(ix)]+=v
 ix[axis]=slice(2,None);new[tuple(ix)]+=v
 return new
def up(v,ns,ds):
 for _ in range((ns-v.shape[1])//2):v=denmul(v,1)
 for _ in range((ds-v.shape[2])//2):v=denmul(v,2)
 assert v.shape[1:3]==(ns,ds)
 return v
def add(v,w,coeff=1):
 ns=max(v.shape[1],w.shape[1]);ds=max(v.shape[2],w.shape[2])
 return up(v,ns,ds)+coeff*up(w,ns,ds)
def uv(c,s,q):return [(c,s),(-s,c),(-c,-s),(s,-c)][q%4]
def Rmat(q,sg):
 def m(c,s):
  a=uv(c,s,q);b=uv(c,s,q+1)
  return np.array([a,(sg*b[0],sg*b[1])],dtype=object)
 C=m(1,0);return [C,2*m(0,1),-C]
def rot(v,ms,axis,transpose=False):
 S=list(v.shape);S[axis]+=2
 out=np.zeros(S,dtype=object)
 for i,m in enumerate(ms):
  ix=[slice(None)]*v.ndim;ix[axis]=slice(i,i+v.shape[axis])
  out[tuple(ix)]+=np.einsum('ij,jabl->iabl',m.T if transpose else m,v)
 return out
def mat(f,l,v,rev=False):
 if l==0:
  return add(V,rot(add(v,L,-1),f[0],1,True)) if rev else add(rot(add(v,V,-1),f[0],1),L)
 if l==1:
  w=np.stack([-v[1],v[0]]) if rev else np.stack([v[1],-v[0]])
  return add(w,vt(t-elt(x=RF),z) if rev else vt(z,t-elt(x=RF)))
 if rev:
  w=v.copy();w[1]*=-1;w=add(w,vt(z,one))
  return add(P,rot(w,f[1],2,True))
 w=rot(add(v,P,-1),f[1],2);w[1]*=-1;return add(w,vt(z,one))
def scalar(v,c=0):return add(v,elt(x=c)[None,None,None,:],-1)
def box(v):return [scalar(v[0:1],F),-v[0:1],scalar(v[1:2],F),-v[1:2]]
# Rows with scale F^2, the true (unperturbed) row is <= 0.
def own(f,i,x):return [F*v for v in box(mat(f,i,x))]
HOST=np.array([[0,-F],[SF,F],[-SF,F]],dtype=object)
def host(v):
 a=np.einsum('ij,jabl->iabl',HOST,v)
 return [a[0:1],scalar(a[1:2],F*HF),scalar(a[2:3],F*HF)]
def elevate(v):
 v=up(v,2*M0+1,2*M1+1)
 return v[0]
def convert_power(x,axis):
 d=x.shape[axis]-1;L0=lcm(*[comb(d,k) for k in range(d+1)])
 b=np.array([[comb(i,k)*(L0//comb(d,k)) if k<=i else 0 for k in range(d+1)] for i in range(d+1)],dtype=object)
 y=np.moveaxis(x,axis,0)
 return np.moveaxis((b@y.reshape(d+1,-1)).reshape(y.shape)//L0,0,axis)
def encode(rows):
 # A true feasible row implies the rational surrogate row minus 40/F <= 0.
 # Per the proof, rigid compositions incur at most 9/F on candidate sites;
 # true terminal host points are in S and Q (norm < 2).
 arr=np.array([elevate(scalar(v,40*F)) for v in rows])
 arr=convert_power(convert_power(arr,1),2)
 assert F*F%H==0
 arr//=F*F//H
 assert int(abs(arr).max())<10**11
 return arr.astype(np.int64)
def blockset(q,sg,o):
 # f0(x)=Y+R_i(x-V). P is the upper-left corner pulled back by k.
 assert q in range(4) and sg in (-1,1) and o in range(8)
 f=(Rmat(o//2,1 if o%2 else -1),Rmat(q,sg))
 pts=[V,E(z),E(one),P,mat(f,2,vt(one,one),True),mat(f,2,vt(z,t),True)]
 R=[v for x in pts for v in own(f,0,x)]
 R += [v for x in pts[1:] for v in host(x)]
 R += [v for x in (K,E(z),E(one)) for v in own(f,2,x)]
 # t>=.577 (strictly smaller than 1/sqrt(3)).
 assert 3*577**2<1000**2
 R +=[F*scalar(t[None,None,None,:],F),F*scalar(-t[None,None,None,:],-(577*F//1000))]
 for s in (s0,s1):R += [F*(-s)[None,None,None,:],F*scalar(s[None,None,None,:],F)]
 # Uniformly forced tip sectors (optional): conservative rational sub-rays.
 # Use rational inward displacement .09, .20 in lengths approximate below.
 dirs=[(0,V,[(-F//2,-SF//2),(F//2,-SF//2)],9,100),
       (1,J,[(F,0),(F//2,SF//2)],1,5),
       (2,K,[(-F,0),(-F//2,SF//2)],1,5)]
 for l,tip,ds,n,d in dirs:
  for ux,uy in ds:R+=own(f,l,add(tip,vt(elt(x=ux*n//d),elt(x=uy*n//d))))
 if not DEEP:
  tip=K if o//2 in (0,3) else J
  R.append(-F*scalar(mat(f,0,tip)[0:1],F)) # selected far endpoint has X>=1
 groups=[encode(R)]
 def mask(fr,to,param):
  x=mat(f,to,mat(f,fr,E(param)),True)
  return host(x)+(own(f,0,x) if to!=0 else [])
 for fr,a,b,sw in [(0,1,2,s0),(2,0,1,s1)]:
  for order in range(4):
   tl=([(a,z),(a,one)] if order==0 else [(b,z),(b,one)] if order==1 else [(a,z),(b,one),(a,sw),(b,sw)] if order==2 else [(a,one),(b,z),(a,sw),(b,sw)])
   groups.append(encode([row for owner,par in tl for row in mask(fr,owner,par)]))
 # At the three-quarter point of E the normalized inverse bad word has length 3.
 for word in (product((1,2),repeat=3) if DEEP else ()):
  x=E(elt(x=3*F//4));R=[]
  for l in word:
   x=mat(f,l,mat(f,0,x),True);R+=host(x)+own(f,0,x)
  groups.append(encode(R))
 ids=[];offset=0
 for g in groups:ids.append(np.arange(offset,offset+len(g)));offset+=len(g)
 return np.concatenate(groups),ids
weights=np.outer([comb(2*M0,i) for i in range(2*M0+1)],[comb(2*M1,i) for i in range(2*M1+1)]) / float(1<<(2*M0+2*M1))
W=np.array([1,2,1,1,1,1,1],dtype=np.int64)
LO=np.array([-13,0,9,0,0,0,0],dtype=np.int64);HI=np.array([13,22,16,16,16,16,16],dtype=np.int64)
BOUNDS=list(zip(LO/16.,HI/16.))
def split(A,axis):
 l=np.moveaxis(A,axis,0);m=l.copy();left=np.empty_like(m);right=np.empty_like(m)
 left[0]=m[0];right[-1]=m[-1]
 for k in range(1,len(l)):
  m=(m[:-1]+m[1:])//2;left[k]=m[0];right[-k-1]=m[-1]
 return np.moveaxis(left,0,axis),np.moveaxis(right,0,axis)
def check(q,sg,o,maxd=24):
 A,ids=blockset(q,sg,o)
 # Cut non-midpoint numerical suggestions early by using one shared center.
 tests=[0];ans=[0]*4;start=list(product(range(4),range(4),range(8 if DEEP else 1)))
 def step(A,k,l,b,c,cands):
  d=k+l;ans[0]+=1;ans[1]=max(ans[1],d)
  M=np.einsum('rijk,ij->rk',A,weights)/H
  def ex(gs):
   ix=np.concatenate([ids[i] for i in gs]);R=M[ix]
   zlp=linprog([0]*7+[1],A_ub=np.c_[R[:,:7],-np.ones(len(ix))],b_ub=-R[:,7],bounds=BOUNDS+[(None,None)],method='highs',options={'threads':1})
   tests[0]+=1
   if not zlp.success or zlp.fun<1e-7:return False
   cand=np.maximum(0,np.rint(-zlp.ineqlin.marginals*1000000))
   if not np.isfinite(cand).all() or np.max(cand)>1000020:return False
   w=cand.astype(np.int64);ss=w>0
   wt=sum(int(v) for v in w[ss])
   if not ss.any() or wt>1000020:return False
   R=np.einsum('a,aijk->ijk',w[ss],A[ix[ss]]) # exact int64 by global coefficient bound
   # Upon global encoding every Bernstein coeff is within 2 units; when
   # bisecting a degree-n direction the error increases by less than n
   # integer units along a de Casteljau path. Nonnegative convex weights at each
   # stage preserve this bound.
   er=2+2*M0*k+2*M1*l
   Vv=R[:,:,:7];active=np.where(Vv>=0,LO,HI)
   low=R[:,:,7]+((Vv//16)*active+((Vv%16)*active)//16).sum(axis=2)
   if low.min()>wt*er*(1+int(W.sum())):return True
   return False
  if ex([0]):ans[2]+=1;return
  alive=cands
  if d>=(8 if DEEP else 4):
   alive=[];prev=set();uncover=set()
   for v,w,word in cands:
    if v not in prev:
     prev.add(v)
     if ex([0,1+v]):uncover.add(v)
    if v in uncover:continue
    key=(v,w)
    if key not in prev:
     prev.add(key)
     if ex([0,1+v,5+w]):uncover.add(key)
    if key in uncover:continue
    if DEEP and d>=10 and ex([0,1+v,5+w,9+word]):continue
    alive.append((v,w,word))
   if not alive:ans[3]+=1;return
  if d>=maxd:raise RuntimeError((q,sg,o,b,k,c,l,alive[:12],len(alive)))
  choose=(1 if k<=l else 2)
  aa,bb=split(A,choose)
  if choose==1:
   step(aa,k+1,l,2*b,c,alive);step(bb,k+1,l,2*b+1,c,alive)
  else:
   step(aa,k,l+1,b,2*c,alive);step(bb,k,l+1,b,2*c+1,alive)
 step(A,0,0,0,0,start)
 assert ans[0]==2*(ans[2]+ans[3])-1
 return q,sg,o,ans,tests[0]

def run(triple):return check(*triple)
if __name__=='__main__':
 import warnings
 from scipy.optimize import OptimizeWarning
 warnings.filterwarnings('ignore',category=OptimizeWarning)
 jobs=1
 args=[]
 for a in sys.argv[1:]:
  if a=='--words':continue
  if a.startswith('--jobs='):jobs=int(a.split('=')[1]);continue
  args.append(int(a))
 assert jobs>0 and len(args) in (0,3)
 charts=[tuple(args)] if args else list(product(range(4),[-1,1],range(8)))
 if jobs==1:result=list(map(run,charts))
 else:
  from multiprocessing import Pool
  with Pool(jobs) as pool:result=pool.map(run,charts)
 for q,sg,o,(vis,d,one,two),n in result:
  print(q,sg,o,vis,d,one,two,n)
 print("ALL",len(result),"charts,",sum(x[3][0] for x in result),"boxes,",sum(x[3][2]+x[3][3] for x in result),"leaves, max depth",max(x[3][1] for x in result))
