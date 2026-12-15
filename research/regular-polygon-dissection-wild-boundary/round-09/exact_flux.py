#!/usr/bin/env python3
"""Exact Q(sqrt(3),U) vertical flux, and exact all-centre solver for odd m.
No floating comparisons in the certified calculation. For odd m the source
centre is in 1/4+Z/2. At fixed source centre all inequalities are affine
in C between explicitly listed breakpoints; solve also all endpoints separately.
"""
from fractions import Fraction as F
from functools import total_ordering
import csv,sys

def add(a,b): return a[0]+b[0],a[1]+b[1]
def neg(a):return -a[0],-a[1]
def mul(a,b):return a[0]*b[0]+3*a[1]*b[1],a[0]*b[1]+a[1]*b[0]
def inv(a):
 d=a[0]*a[0]-3*a[1]*a[1];return a[0]/d,-a[1]/d
def sg(a):return (a>0)-(a<0)
def sg2(x):
 a,b=x;s,t=sg(a),sg(b)
 if not s:return t
 if not t or s==t:return s
 return s*sg(a*a-3*b*b)
@total_ordering
class E:
 __slots__=('a','b')
 def __init__(self,a=0,b=0):
  if isinstance(a,E):self.a,self.b=a.a,a.b;return
  self.a=tuple(map(F,a)) if isinstance(a,tuple) else (F(a),F(0));self.b=tuple(map(F,b)) if isinstance(b,tuple) else (F(b),F(0))
 def __add__(self,o):o=E(o);return E(add(self.a,o.a),add(self.b,o.b))
 __radd__=__add__
 def __neg__(self):return E(neg(self.a),neg(self.b))
 def __sub__(self,o):return self+-E(o)
 def __rsub__(self,o):return E(o)+-self
 def __mul__(self,o):o=E(o);return E(add(mul(self.a,o.a),mul(mul(self.b,o.b),RAD)),add(mul(self.a,o.b),mul(self.b,o.a)))
 __rmul__=__mul__
 def __truediv__(self,o):
  o=E(o);d=inv(add(mul(o.a,o.a),neg(mul(mul(o.b,o.b),RAD))));return self*E(mul(o.a,d),neg(mul(o.b,d)))
 def sign(self):
  s,t=sg2(self.a),sg2(self.b)
  if not s:return t
  if not t or s==t:return s
  return s*sg2(add(mul(self.a,self.a),neg(mul(mul(self.b,self.b),RAD))))
 def __lt__(self,o):return (self-o).sign()<0
 def __eq__(self,o):return (self-o).sign()==0
 def __hash__(self):return hash((self.a,self.b))
 def __abs__(self):return -self if self.sign()<0 else self
 def __str__(self):return '('+','.join(str(v) for v in self.a+self.b)+')'
 def approx(self):
  import math
  r=math.sqrt(3);u=math.sqrt(float(RAD[0])+float(RAD[1])*r)
  return float(self.a[0])+float(self.a[1])*r+(float(self.b[0])+float(self.b[1])*r)*u

def setup(m,k):
 global RAD,H,U,W,K,CO,L,MM,KK
 MM,KK=m,k;RAD=(F(-k*k),F(m*m,2));H=E(F(m,2));U=E(0,1);W=(U+k)/2;K=abs(U-k)/2;CO=E(F(3*m,2*k))/U;L=8*m+12

def p(y,sign):
 r=abs(y)
 if r>H or (r==H and y.sign()*sign>0):return E(0)
 return 2-r/H

def q(y):return CO*min(E(KK),U,max(E(0),W-abs(y)))

def phases(c,C):return [E(0),E(F(1,4)),E(F(1,2)),c+H,c,C+W,C-W]

def constraints(c,C):
 """All linear-form values >=0 iff exact projected Hall. All phases, both limits."""
 # centres must overlap id,h and support maxima differ by <=1
 yield H+W-abs(c)-abs(C)
 yield 1-abs(abs(c)+H-abs(C)-W)
 for t in phases(c,C):
  for sign in (-1,1):
   # choose a fixed sufficiently large unwrapped integer range. L=8m+12; centres bounded.
   rows=[];F0=E(0)
   for n in range(-L,L+1):
    y=t+n;rows.append((p(y-c,sign),p(y+c,sign),q(y-C),q(y+C)))
   for n in range(len(rows)-1):
    a,b,r,s=rows[n];aa,bb,rr,ss=rows[n+1];F0+=a+b-r-s
    yield a-F0;yield rr-F0;yield bb+F0;yield s+F0
   a,b,r,s=rows[-1];F0+=a+b-r-s;yield F0;yield -F0

def valid(c,C):return all(x>=0 for x in constraints(c,C))

def odd_solver(m,k,c,cl,ch):
 """At fixed c, return exact intervals (open/closed endpoints flagged), and isolated points.
 cl/ch are exact outer bounds on C. Interpolation is exact on each open cell.
 """
 c,cl,ch=E(c),E(cl),E(ch)
 # Each phase is t=A*C+B, and width breakpoints occur when n+t +/- centre equals a width breakpoint.
 forms=[(0,E(0)),(0,E(F(1,4))),(0,E(F(1,2))),(0,c+H),(0,c),(1,W),(1,-W)]
 marks={cl,ch,E(0)}
 for a,b in forms:
  for typ in range(4):
   A=a+(0 if typ<2 else -1 if typ==2 else 1)
   B=b+( -c if typ==0 else c if typ==1 else E(0))
   if not A:continue
   for r in ([-H,E(0),H] if typ<2 else [-W,-K,K,W]):
    for n in range(-L,L+1):
     v=(r-B-n)/A
     if cl<v<ch:marks.add(v)
 # signed support overlap and folded max bound break at C=0 only; abs(c)+H-abs(C)-W=0 may add kink
 for v in [abs(c)+H-W,-(abs(c)+H-W)]:
  if cl<v<ch:marks.add(v)
 marks=sorted(v for v in marks if cl<=v<=ch)
 points=[v for v in marks if valid(c,v)]
 intervals=[]
 for a,b in zip(marks,marks[1:]):
  x=(2*a+b)/3;y=(a+2*b)/3;lo,hi=a,b;ok=True
  # all scalar constraints affine inside the cell; endpoints use open-cell limits, not point values
  for vx,vy in zip(constraints(c,x),constraints(c,y)):
   if vx==vy:
    if vx<0:ok=False;break
   else:
    # linear root; clipping inclusive as inequalities weak, original cell open
    z=x-vx*(y-x)/(vy-vx)
    if vy>vx:lo=max(lo,z)
    else:hi=min(hi,z)
    if lo>hi:ok=False;break
  if ok and (lo<hi or a<lo==hi<b):intervals.append((lo,hi,lo>a,hi<b))
 return intervals,points,len(marks)

if __name__=='__main__':
 mode=sys.argv[1] if len(sys.argv)>1 else 'witness'
 if mode=='witness':
  setup(2,1);c=E(0);C=E(F(1,3));v=list(constraints(c,C));print('m=2,k=1,c=0,C=1/3: exact LEVEL-FLUX',all(x>=0 for x in v),'constraints',len(v),'negative',sum(x<0 for x in v));assert all(x>=0 for x in v)
 elif mode=='odd':
  for m,k in [(3,1),(3,2),(5,1)]:
   setup(m,k);total=0
   # All allowed c of odd m: +/- (1/4+j/2) with |c|<=W+1/2.
   j=0
   while E(F(1,4)+F(j,2))<=W+F(1,2):
    for s in (-1,1):
     c=E(s*(F(1,4)+F(j,2)));bound=H+W-abs(c)
     # every centre in [-bound,bound] allowed, exact all-centre check
     ints,pts,marks=odd_solver(m,k,c,-bound,bound);total+=len(ints)+len(pts)
     if ints or pts:
      print('m,k,c',m,k,c,'marks',marks,'intervals',len(ints),'points',len(pts),flush=True)
      for l,h,il,ih in ints:print(' interval',str(l),str(h),il,ih,'approx',l.approx(),h.approx(),flush=True)
      for p0 in pts:print(' point',str(p0),'approx',p0.approx(),flush=True)
    j+=1
   print('TOTAL',m,k,total,flush=True)
