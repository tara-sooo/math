# Independent exact witness check, adapted from E5 coordinates and checker:
# https://github.com/tara-sooo/math/blob/873bca48a4b2596c439c99c6b19b10f1d44a2536/research/dudeney-reflections/E/witness_separators.py
import sympy as S
h,q=S.symbols('h q', real=True); R=S.Rational
G=S.groebner([h*h-3,4*q*q-6*q+3-h],q,h,domain=S.QQ)
hlo,hhi=R(1732,1000),R(1733,1000); qlo,qhi=R(254,1000),R(255,1000)
assert hlo*hlo<3<hhi*hhi and 0<3-4*qhi<3-4*qlo and (3-4*qhi)**2<4*hlo-3<4*hhi-3<(3-4*qlo)**2
def rem(x): return S.Poly(G.reduce(S.expand(x))[1],q,h,domain=S.QQ)
def sign(x):
 p=rem(x)
 if p.is_zero:return 0
 lo=hi=R(0)
 for (j,k),c in p.terms():
  a,b=qlo**j*hlo**k,qhi**j*hhi**k
  lo+=min(c*a,c*b);hi+=max(c*a,c*b)
 assert lo>0 or hi<0,(p,lo,hi)
 return 1 if lo>0 else -1
def V(x,y):return S.Matrix([x,y])
def det(u,v):return u[0]*v[1]-u[1]*v[0]
def side(a,b,z):return det(b-a,z-a)
def eq(u,v):return all(rem(z).is_zero for z in u-v)
def pairs(poly):return list(zip(poly,poly[1:]+poly[:1]))
def area(poly):return sum(det(x,y) for x,y in pairs(poly))/2
d=(3-4*q)/2;e=h-d
L=V(-q,h*(1-q));M=V(0,0);P=V(d,0);X=V(d,h/2);T=2*X-L;F=V(h,0);Y=F-X;Q=V(e,0);RR=-L
J=V(-e,0);H=V(-e,h/2);O=V(-e,h);N=V(d,h);K=V(d-e,h)
source=[[L,M,P,X],[X,P,F,T],[Q,Y,F],[M,RR,Y,Q]]
target=[[L,M,P,X],[X,N,K,L],[O,H,K],[M,L,H,J]]
conv=contain=sep=0
for poly in source+target:
 for i,(a,b) in enumerate(pairs(poly)):
  for j,z in enumerate(poly):
   if j not in (i,(i+1)%len(poly)):
    assert sign(side(a,b,z))==1;conv+=1
for poly in source:
 for z in poly:
  for a,b in pairs([L,RR,T]):assert sign(side(a,b,z))>=0;contain+=1
for poly in target:
 for z in poly:
  for f in [z[0]+e,d-z[0],z[1],h-z[1]]:assert sign(f)>=0;contain+=1
# Independently search supporting lines of both convex polygons for each pair.
from itertools import combinations
for layout in (source,target):
 for a,b in combinations(layout,2):
  found=False
  for own,other in [(a,b),(b,a)]:
   for x,y in pairs(own):
    if all(sign(side(x,y,z))<=0 for z in other):found=True;break
   if found:break
  assert found,(a,b);sep+=1
for f,src,dst in zip([lambda z:z,lambda z:2*X-z,lambda z:z-2*Y,lambda z:-z],source,target):
 assert len(src)==len(dst) and all(any(eq(f(z),w) for w in dst) for z in src) and all(any(eq(f(z),w) for z in src) for w in dst)
 assert sign(area(src))>0 and rem(area(src)-area(dst)).is_zero
assert rem(area([L,RR,T])-3).is_zero and rem((d+e)*h-3).is_zero
assert rem(sum(map(area,source))-3).is_zero and rem(sum(map(area,target))-3).is_zero
for a,b in pairs([L,RR,T]):assert rem((a-b).dot(a-b)-4*h).is_zero
print(dict(sympy=S.__version__,strict_convexity=conv,containment=contain,pairwise_separations=sep,maps=4,triangle_side_squared='4*h',area='3'))
