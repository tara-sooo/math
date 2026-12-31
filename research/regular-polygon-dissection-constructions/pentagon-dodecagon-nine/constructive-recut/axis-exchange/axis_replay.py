"""Independent verification of the five placed pairs, the different two mirror permutations, and the exact unfilled regions. Standard library + recut/field.py. Does not call the discovery routines or use floating-point geometry."""
import json,sys
from pathlib import Path
from collections import Counter
base=Path(sys.argv[1]) if len(sys.argv)>1 else Path(__file__).parent/'input'/'recut'
sys.path.insert(0,str(base));import field as F
def k(d):return F.K(d[0],tuple(map(tuple,d[1])))
def p(a):return tuple((k(x),k(y))for x,y in a)
def edges(v):return zip(v,v[1:]+v[:1])
def minus(a,b):return a[0]-b[0],a[1]-b[1]
def dot(a,b):return a[0]*b[0]+a[1]*b[1]
def cross(a,b):return a[0]*b[1]-a[1]*b[0]
def area2(r):return sum((cross(a,b)for a,b in edges(r)),F.ZERO)
def occurs(x,a,b):
 d=minus(b,a);t=minus(x,a);return not cross(d,t) and dot(t,d).sign()>=0 and dot(minus(x,b),d).sign()<=0
def simple(r):
 n=len(r);assert n>=3 and len(set(r))==n and area2(r).sign()>0
 for i,(a,b) in enumerate(edges(r)):
  for j,(c,d)in enumerate(edges(r)):
   if j<=i or (j-i)%n in(1,n-1):continue
   u,v=cross(minus(b,a),minus(c,a)).sign(),cross(minus(b,a),minus(d,a)).sign();w,h=cross(minus(d,c),minus(a,c)).sign(),cross(minus(d,c),minus(b,c)).sign()
   assert u*v>=0 or w*h>=0
   assert not any(occurs(pt,x,y)for pt,x,y in ((a,c,d),(b,c,d),(c,a,b),(d,a,b)))
 return r
def cover(rs,b):
 vs=list(dict.fromkeys(z for r in [*rs,b]for z in r));index={z:i for i,z in enumerate(vs)};cnt=Counter()
 for pos,r in enumerate([*rs,b]):
  simple(r);sg=-1 if pos==len(rs)else 1
  for u,v in edges(r):
   d=minus(v,u);z=sorted((dot(d,minus(w,u)),index[w])for w in vs if occurs(w,u,v));assert z[0][1]==index[u]and z[-1][1]==index[v]
   for (_,i),(_,j)in zip(z,z[1:]):cnt[(min(i,j),max(i,j))]+=sg*(1 if i<j else-1)
 assert not any(cnt.values())and sum((area2(r)for r in rs),F.ZERO)==area2(b)
def eq(a,b):
 return any(tuple(a)==tuple((b+b)[s:s+len(b)]) for s in range(len(b)))
def mirror(a):return tuple((-x,y)for x,y in a[::-1])
def isregular(p,n):
 assert len(p)==n and area2(p)==6*F.ONE;v=[minus(b,a)for a,b in edges(p)]
 assert len(set(dot(d,d)for d in v))==1;turn={(dot(d,e),cross(d,e))for d,e in edges(v)}
 assert len(turn)==1 and next(iter(turn))[1].sign()>0
def verify(data):
 parent=list(map(p,data['parents']));rs=list(map(p,data['residual_halves']));pieces=[(p(a),p(b))for a,b in data['pieces']]
 for t,n in enumerate((5,12)):
  isregular(parent[t],n);assert all(x.sign()>=0 for x,y in rs[t])
  cover([q[t]for q in pieces]+[rs[t],mirror(rs[t])],parent[t])
 assert len(pieces)==5 and len(rs[0])==len(rs[1])==9 and area2(rs[0])==area2(rs[1])==k(data['twice_residual_half'])
 S=[0,1,2,4,3];T=[0,2,1,3,4]
 for side,perm in ((0,S),(1,T)):
  for i,j in enumerate(perm):
   assert eq(mirror(pieces[i][side]),pieces[j][side]);assert any(perm[i]!=i for i in range(5))
 for (ps,qs),rec in zip(pieces,data['motions']):
  inv,a,b,v=rec;a,b=k(a),k(b);x0,y0=k(v[0]),k(v[1]);assert a*a+b*b==F.ONE and inv in(-1,1)
  out=tuple((x0+a*x-b*(inv*y),y0+b*x+a*(inv*y))for x,y in ps)
  assert eq(out if inv==1 else out[::-1],qs)
 print('verified 5 exact positive Jordan pairs; 5 and 12 regular parent boundaries, exact disjoint closed coverings with unfilled half-gaps; mirror permutations [0,1,2,4,3] versus [0,2,1,3,4]; two half-gaps both 9-sided, common area',float(area2(rs[0]))/2,'; NO nine-piece completion')
if __name__=='__main__':verify(json.loads(Path(sys.argv[2]if len(sys.argv)>2 else Path(__file__).parent/'axis-exchange-exact.json').read_text()))
