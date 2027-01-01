"""A rational, outward-rounded certificate: no orientation or translation of this T in H."""
from fractions import Fraction as F
from itertools import combinations
# sqrt2<1.416, so cardinal/diagonal support of true H <= 1.208, 1.708.
assert F(1416,1000)**2>2
# L>2.197, proven by (L_min^2-2)^2 <8. L<9/4 similarly.
lm=F(2197,1000);assert 0<lm*lm-2 and (lm*lm-2)**2<8
assert ((F(9,4))**2-2)**2>8
# tan(pi/8) = sqrt2-1 <5/12.
assert (1+F(5,12))**2>2
step=F(1,240);margin=F(1,64)
assert 2*F(9,4)*F(3,2)*step/2<margin
ns=[(1,0),(-1,0),(0,1),(0,-1),(1,1),(1,-1),(-1,1),(-1,-1)]
bnd=[F(1208,1000)]*4+[F(1708,1000)]*4
V=[(1-lm,0),(F(1,2),0),(0,lm)]
def possible(t):
 c=(1-t*t)/(1+t*t);s=2*t/(1+t*t)
 v=[(x*c-y*s,x*s+y*c)for x,y in V]
 B=[k+margin-max(a*x+b*y for x,y in v)for (a,b),k in zip(ns,bnd)]
 # Bounded intersection has a vertex (also true for segment/point).
 for j,k in combinations(range(8),2):
  a,b=ns[j];c,d=ns[k];det=a*d-b*c
  if not det:continue
  x=(d*B[j]-b*B[k])/det;y=(a*B[k]-c*B[j])/det
  if all(a*x+b*y<=z for (a,b),z in zip(ns,B)):return True
 return False
assert all(not possible(j*step) for j in range(101))
print('checked 101 outward-rounded rational orientations; no containing translate')
