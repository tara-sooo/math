"""Bounded-perturbation, disk-triangulation certificate for two parent assemblies.
A triangulation with positive signed face areas and one simple exterior boundary
gives a one-sheeted piecewise-linear map of the embedded disk, hence a tiling.
This program checks unconditional finite predicates; exact congruence and the
regular boundary of the deformed parent are additional inputs, not assumptions
that this program establishes. It does not read or execute downloaded code.
Input may be a four-key JSON (30L,30R,60L,60R contains edges in SVG units).
"""
from functools import lru_cache
from itertools import product
from fractions import Fraction
from collections import defaultdict
import json,sys
from pathlib import Path
def cr(a,b,c):return (b[0]-a[0])*(c[1]-a[1])-(b[1]-a[1])*(c[0]-a[0])
def area(p):return sum(a[0]*b[1]-a[1]*b[0] for a,b in zip(p,p[1:]+p[:1]))
def faces(E):
 from functools import cmp_to_key
 adj=defaultdict(set)
 for a,b in E:adj[a].add(b);adj[b].add(a)
 def cmp(p,a,b):
  u=(a[0]-p[0],a[1]-p[1]);v=(b[0]-p[0],b[1]-p[1]); h=lambda e:e[1]<0 or (e[1]==0 and e[0]<0)
  if h(u)!=h(v):return int(h(u))-int(h(v))
  c=cr((0,0),u,v);assert c
  return -1 if c>0 else 1
 adj={a:sorted(bs,key=cmp_to_key(lambda b,c:cmp(a,b,c))) for a,bs in adj.items()}
 avail={(a,b) for a,bs in adj.items() for b in bs}; res=[]
 while avail:
  p=[]; start=min(avail);a,b=start
  while True:
   avail.remove((a,b));p.append(a);q=adj[b][adj[b].index(a)-1];a,b=b,q
   if (a,b)==start:break
  assert len(set(p))==len(p) and area(p)!=0
  res.append(tuple(p))
 assert sum(area(p)<0 for p in res)==1 
 return sorted(res,key=lambda p:(area(p)<0,min(p),p))
def triangulation(p,margin,restrict):
 # margin in doubled coordinates, i.e. 1 = 1/2 SVG coordinate unit.
 t=len(p); corners={}
 for q in p:
  q=tuple(q); ds=[margin,margin]
  if restrict:
   if q[0] in [1707,22967]:ds[0]=0
   if q[1] in [5553,26813]:ds[1]=0
  corners[q]=list({(q[0]*2+v*ds[0],q[1]*2+w*ds[1]) for v,w in product((-1,1),repeat=2)})
 @lru_cache(None)
 def tri(i,k,j):
  a,b,c=p[i],p[k],p[j];h=cr(a,b,c)*4
  cheap=4*margin*(abs(b[0]-a[0])+abs(b[1]-a[1])+abs(c[0]-a[0])+abs(c[1]-a[1]))+8*margin**2
  if h>cheap:return True
  if h<=0:return False
  return min(cr(u,v,w) for u in corners[a] for v in corners[b] for w in corners[c])>0 
 @lru_cache(None)
 def solve(i,j):
  if j==i+1:return ()
  candidates=sorted(range(i+1,j),key=lambda k:-cr(p[i],p[k],p[j]))
  for k in candidates:
   if not tri(i,k,j):continue
   a=solve(i,k)
   if a is None:continue
   b=solve(k,j)
   if b is not None:return a+((i,k,j),)+b
  return None
 return solve(0,t-1)
def run(mesh,margin):
 for key,ee in mesh.items():
  E={tuple(sorted(map(tuple,e))) for e in ee};fs=[p for p in faces(E) if area(p)>0]
  R=[triangulation(p,margin,key.endswith('L')) for p in fs]
  print(key,'pieces',len(fs),'triangles',sum(map(len,[t for t in R if t is not None])),'failed face indices (zero-based)',[i for i,u in enumerate(R) if u is None])
if __name__=='__main__':
 x=json.loads(Path(sys.argv[1]).read_text());run(x,int(sys.argv[2] if len(sys.argv)>2 else 2))

