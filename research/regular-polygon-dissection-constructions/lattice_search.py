import numpy as np,json
from math import pi,sqrt,cos,sin
from itertools import permutations
from collections import Counter
from shapely.geometry import Polygon
from shapely.affinity import translate
from shapely.ops import unary_union
from shapely import set_precision

def reg(n,a,theta):
 t=theta+np.arange(n)*2*pi/n;return Polygon(a/(2*sin(pi/n))*np.c_[np.cos(t),np.sin(t)])
def comps(p):
 if p.geom_type=='Polygon':return [p] if p.area>1e-8 else []
 if hasattr(p,'geoms'):return [q for x in p.geoms for q in comps(x)]
 return []
def signature(p):
 if p.interiors:return None
 v=np.array(p.exterior.coords[:-1]);changed=True
 while changed and len(v)>3:
  a=v-np.roll(v,1,axis=0);b=np.roll(v,-1,axis=0)-v;cross=a[:,0]*b[:,1]-a[:,1]*b[:,0];keep=abs(cross)>1e-7
  changed=not np.all(keep);v=v[keep]
 return v

def gap_error(P,Q):
 a,b=signature(P),signature(Q)
 if a is None or b is None or len(a)!=len(b):return np.inf
 A=np.sum((a[:,None,:]-a[None,:,:])**2,axis=2);best=np.inf
 for d in [1,-1]:
  for z in range(len(b)):
   x=b[(z+d*np.arange(len(b)))%len(b)];B=np.sum((x[:,None,:]-x[None,:,:])**2,axis=2);best=min(best,float(np.max(abs(A-B))))
 return best

def run():
 L=sqrt(2+4/sqrt(3));H=reg(6,L,0);counts=Counter();best=None;near=[];radii=np.linspace(3.2,4.4,7);angles=np.arange(5)*pi/30;phases=[(i/5-.4,j/5-.4) for i in range(5) for j in range(5)]
 for period in radii:
  for theta in angles:
   u=period*np.array([cos(theta),sin(theta)]);v=period*np.array([cos(theta+pi/3),sin(theta+pi/3)]);shifts=np.array([i*u+j*v for i in range(-2,3) for j in range(-2,3)])
   for phi in np.arange(5)*pi/60:
    D=reg(12,1,phi)
    for a,b in phases:
     centers=shifts+a*u+b*v;ids=np.argsort(np.sum(centers**2,axis=1))[:3]
     for k in [2,3]:
      t=centers[ids[:k]];counts['tested']+=1;P=[H.intersection(translate(D,*z)) for z in t];Q=[translate(p,*(-z)) for p,z in zip(P,t)]
      if min(p.area for p in P)<1e-8:counts['empty']+=1;continue
      A=unary_union(P);B=unary_union(Q)
      if sum(p.area for p in P)-A.area>1e-7 or sum(p.area for p in Q)-B.area>1e-7:counts['overlap']+=1;continue
      U=comps(H.difference(A));V=comps(D.difference(B));counts['disjoint']+=1
      if max(len(U),len(V))>5-k:counts['too_many_components']+=1;continue
      if len(U)!=len(V) or not U:counts['unequal_components']+=1;continue
      counts['comparable']+=1
      err=min(max(gap_error(x,V[j]) for x,j in zip(U,perm)) for perm in permutations(range(len(V))))
      if np.isfinite(err):
       counts['matching_vertex_counts']+=1
       if best is None or err<best['error']:best=dict(error=err,period=float(period),theta=float(theta),phi=float(phi),phase=[a,b],overlaps=k,components=len(U),translations=t.tolist())
       if err<1e-8:near.append(best);print('CANDIDATE',best,flush=True)
 print('FINAL',dict(counts),best,'near',len(near));return dict(counts=counts,best=best,near=near)
if __name__=='__main__':open('lattice-results.json','w').write(json.dumps(run(),indent=2))
