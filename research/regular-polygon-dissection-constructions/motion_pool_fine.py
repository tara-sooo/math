import numpy as np
from scipy.optimize import milp, LinearConstraint, Bounds
from scipy.sparse import csc_matrix,vstack
from shapely.geometry import Polygon, GeometryCollection
from shapely.affinity import affine_transform
from shapely.ops import unary_union
from shapely import set_precision
from math import sin,cos,pi,sqrt
import json,sys

def poly(n,a,theta=0):
 t=theta+np.arange(n)*2*pi/n;return a/(2*sin(pi/n))*np.column_stack((np.cos(t),np.sin(t)))
def parents(m,n):
 a=sqrt(n/np.tan(pi/n)/(m/np.tan(pi/m)));return poly(m,a),poly(n,1)
def inside(V,X,eps=1e-9):
 E=np.roll(V,-1,axis=0)-V;D=X[:,None,:]-V[None,:,:];return np.all(E[None,:,0]*D[:,:,1]-E[None,:,1]*D[:,:,0]>=-eps,axis=1)
def samples(V,N=6):
 return np.unique(np.round(np.array([(a*V[i]+b*V[(i+1)%len(V)])/N for i in range(len(V)) for a in range(N+1) for b in range(N+1-a)]),10),axis=0)
def pool(P,Q):
 A=np.vstack([P,(P+np.roll(P,-1,axis=0))/2,[[0,0]]]);B=np.vstack([Q,(Q+np.roll(Q,-1,axis=0))/2,[[0,0]]]);out={}
 # directions every 15 degrees, both handednesses; anchor vertices, side midpoints and centers
 for sign in (1,-1):
  for a in np.unique(np.r_[np.arange(24)*pi/12,np.arange(24)*pi/12+pi/24]):
   M=np.array([[cos(a),-sign*sin(a)],[sin(a),sign*cos(a)]])
   for x in A:
    for y in B:
     z=y-M@x;key=tuple(np.round(np.r_[M.ravel(),z],9));out[key]=(M,z)
 return list(out.values())
def tf(P,M,z):return affine_transform(P,[*M[0],*M[1],*z])
def clean(P):return set_precision(P,1e-9)
def union(P):return unary_union(P) if P else GeometryCollection()
def propagate(P,Q,moves,maxiter=7,tol=1e-7):
 D=[clean(P.intersection(tf(Q,M.T,-M.T@z))) for M,z in moves]
 for it in range(maxiter+1):
  I=[clean(tf(d,M,z)) for d,(M,z) in zip(D,moves)]
  lack=max(P.difference(union(D)).area,Q.difference(union(I)).area)
  if lack>tol:return 'leak',it,lack,None
  F=[]
  for i,(M,z) in enumerate(moves):
   a=D[i].difference(union([d for j,d in enumerate(D) if i!=j]));b=I[i].difference(union([d for j,d in enumerate(I) if i!=j]));F.append(clean(union([a,tf(b,M.T,-M.T@z)])))
  if any(f.difference(d).area>tol for f,d in zip(F,D)):return 'conflict',it,0,None
  G=[clean(tf(f,M,z)) for f,(M,z) in zip(F,moves)];new=[]
  for i,(M,z) in enumerate(moves):
   x=D[i].difference(union([d for j,d in enumerate(F) if i!=j]));x=x.difference(tf(union([d for j,d in enumerate(G) if i!=j]),M.T,-M.T@z));new.append(clean(x))
  if sum(d.area for d in D)-sum(d.area for d in new)<tol:
   overlap=max(sum(d.area for d in D)-P.area,sum(d.area for d in I)-Q.area)
   if overlap<tol and all(d.geom_type=='Polygon' and not d.interiors and d.area>tol for d in D):return 'constructed',it,overlap,D
   return 'stable_ambiguous',it,overlap,None
  D=new
 return 'cap',maxiter,0,None

def search(m,n,k,rounds=6):
 P,Q=parents(m,n);p,q=Polygon(P),Polygon(Q);A,B=samples(P),samples(Q);mp=pool(P,Q);cs=[];ms=[];area=[]
 # deduplicate coverage masks; choose the first motion for each, then include only candidates that cover a parent tip in either placement
 for M,z in mp:
  mask=np.r_[inside(Q,A@M.T+z),inside(P,(B-z)@M)]
  if np.sum(mask)<8:continue
  a=p.intersection(tf(q,M.T,-M.T@z)).area
  if a<1e-7:continue
  cs.append(mask);ms.append((M,z));area.append(a)
 # Keep the smallest-domain motion for each finite sample mask; tie break by list order.
 uniq={}
 for j,mask in enumerate(cs):
  key=np.packbits(mask).tobytes()
  if key not in uniq or area[j]<area[uniq[key]]:uniq[key]=j
 ids0=list(uniq.values());cs=[cs[j] for j in ids0];ms=[ms[j] for j in ids0];area=[area[j] for j in ids0]
 C=np.array(cs,dtype=np.int8).T;print('pool',m,n,len(mp),len(ms),'samples',len(A),len(B),flush=True)
 C=csc_matrix(C,dtype=float);K=len(ms);rng=np.random.default_rng(303);cuts=[];hist={};records=[];statuses=[]
 for j in range(rounds):
  mat=vstack([C,np.ones((1,K)),*cuts],format='csc');lo=np.r_[np.ones(C.shape[0]),k,np.full(len(cuts),-np.inf)];hi=np.r_[np.full(C.shape[0],np.inf),k,np.full(len(cuts),k-1)];cost=np.array(area)/p.area+rng.uniform(0,.01,K)
  opt=milp(cost,integrality=np.ones(K),bounds=Bounds(0,1),constraints=LinearConstraint(mat,lo,hi),options={'time_limit':3,'mip_rel_gap':.1});statuses.append(int(opt.status))
  if opt.x is None:print('no tuple',j,opt.status,flush=True);break
  ids=np.flatnonzero(opt.x>.5);row=np.zeros(K);row[ids]=1;cuts.append(csc_matrix(row.reshape(1,-1)));motions=[ms[i] for i in ids]
  if len(ids)!=k or not np.all(np.asarray(C[:,ids].sum(axis=1)).ravel()>=1):print('bad optimizer result',flush=True);continue
  try:state,it,v,D=propagate(p,q,motions)
  except Exception as e:state,it,v,D='geometry_error',0,0,None
  hist[state]=hist.get(state,0)+1;rec={'moves':[[M.tolist(),z.tolist()] for M,z in motions],'state':state,'iteration':it,'metric':v};records.append(rec);print(j,state,it,v,flush=True)
  if D is not None:rec['pieces']=[list(d.exterior.coords) for d in D];break
 return dict(pair=[m,n],k=k,pool=len(mp),active=len(ms),samples=[len(A),len(B)],hist=hist,records=records,statuses=statuses)
if __name__=='__main__':
 m,n,k=map(int,sys.argv[1:4]);res=search(m,n,k,int(sys.argv[4]) if len(sys.argv)>4 else 6);open(f'search-{m}-{n}.json','w').write(json.dumps(res,indent=2));print('FINAL',res['hist'],flush=True)
