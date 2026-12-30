#!/usr/bin/env python3
"""Exact rational stability test for the two square-side straight segment graphs.
Coordinates are in the SVG display scale. Input is the NUMERICAL mesh, not an exact
solution of either regular-polygon dissection. The statement certified is conditional."""
from fractions import Fraction as F
from collections import defaultdict,Counter
import itertools, math, json,sys, pathlib
BOUNDS=[(1707,22967),(5553,26813)]
def boundary(a):return {i for i in range(2) if a[i] in BOUNDS[i]}
def isbd(e):return any(i in boundary(e[0]) and e[1][i]==e[0][i] for i in range(2))
def cross(a,b,c):return (b[0]-a[0])*(c[1]-a[1])-(c[0]-a[0])*(b[1]-a[1])
def det(a,b):return a[0]*b[1]-a[1]*b[0]
def sub(a,b):return tuple(x-y for x,y in zip(a,b))
def meet(e,f):
 a,b=e;c,d=f;v=sub(b,a);w=sub(d,c);t=F(det(sub(c,a),w),det(v,w));return tuple(x+t*y for x,y in zip(a,v))
def ranges(a,d):
 # integer units scaled so all tolerance endpoints integral
 return [(a[i],a[i]) if i in boundary(a) else (a[i]-d,a[i]+d) for i in (0,1)]
def boxpts(a,d):return list(set(itertools.product(*ranges(a,d))))
def ori(a,b,c,d):
 # multi-affine, extrema at corners of the six-dimensional box.
 # First use integer L1 error bound to avoid most branching
 z=cross(a,b,c); R=2*d*(sum(abs(t) for t in sub(b,a))+sum(abs(t) for t in sub(c,a)))+8*d*d
 if z>R:return 1
 if z<-R:return -1
 vals=[cross(x,y,z) for x in boxpts(a,d) for y in boxpts(b,d) for z in boxpts(c,d)]
 return (1 if min(vals)>0 else -1 if max(vals)<0 else 0)
def classify(e,f,d):
 for i in (0,1):
  a,b=sorted([q[i] for q in e]);c,h=sorted([q[i] for q in f])
  if max(a,c)>min(b,h)+2*d:return 'box'
 a,b=e;c,h=f
 common=set(e)&set(f)
 if common:
  q,=common; assert len(boundary(q))==2 or boundary(q), (e,f)
  aa=next(x for x in e if x!=q);cc=next(x for x in f if x!=q)
  if ori(q,aa,cc,d):return 'shared-boundary-vertex'
  return 'ambiguous-shared'
 x,y=ori(a,b,c,d),ori(a,b,h,d)
 if x*y==1:return 'same'
 z,w=ori(c,h,a,d),ori(c,h,b,d)
 if z*w==1:return 'same'
 if x*y==z*w==-1:return 'transverse'
 return 'unresolved'
def read():
 ar=json.loads(pathlib.Path(__file__).with_name('input-mesh.json').read_text())
 return [[tuple(tuple(a) for a in e) for e in ar[n]]for n in ('30','60')]
def test(d):
 a,b=read(); A=list(filter(lambda x:not isbd(x),a));B=list(filter(lambda x:not isbd(x),b))
 C=Counter();U=[];X=[]
 for i,e in enumerate(A):
  for j,f in enumerate(B):
   q=classify(e,f,d);C[q]+=1
   if q=='transverse':X.append((i,j))
   if q.startswith(('ambiguous','unresolved')):U.append((i,j,e,f))
 return dict(C),U,X
if __name__=='__main__':
 for d in map(int,sys.argv[1:] or [0,1,2,3,5,8]):
  C,U,X=test(d);print('d=',d,C,'unresolved',U[:8])
