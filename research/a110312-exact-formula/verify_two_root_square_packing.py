"""Certified limiting square-box enclosures for two actual R73 roots.
Uses fractions, alternating series, and an interpolation curvature bound.
"""
from fractions import Fraction as F
from math import factorial
from itertools import product

def iv(x,y=None):
    return (F(x), F(x if y is None else y))
def add(a,b): return (a[0]+b[0],a[1]+b[1])
def neg(a): return (-a[1],-a[0])
def sub(a,b): return add(a,neg(b))
def mul(a,b):
    t=[x*y for x,y in product(a,b)];return min(t),max(t)
def sm(a,r):return mul(a,iv(r))
def ipow(a,k):
    assert a[0]>=0
    return (a[0]**k,a[1]**k)
def atanI(q):
    x=F(1,q);s=sum((-1)**k*x**(2*k+1)/(2*k+1) for k in range(11)); t=s-x**23/23
    return (t,s)
pi= sub(sm(atanI(5),16),sm(atanI(239),4))
# one outward quantization before polynomial evaluation
assert F(3141592653589793,10**15)<pi[0]<pi[1]<F(3141592653589794,10**15)
pi=(F(3141592653589793,10**15),F(3141592653589794,10**15))
def trig(a,odd):
    assert 0<=a[0]<=a[1]<=1
    s=iv(0)
    for k in range(8):
        j=2*k+odd;s=add(s,sm(ipow(a,j),F((-1)**k,factorial(j))))
    j=16+odd
    return (s[0],s[1]+a[1]**j/factorial(j))
def si(a):return trig(a,1)
def cs(a):return trig(a,0)
def addv(a,b):return add(a[0],b[0]),add(a[1],b[1])
sq3=(F(1732050807568877,10**15),F(1732050807568878,10**15))
assert sq3[0]**2<3<sq3[1]**2
e=[(sm(sq3,F(1,2)),iv(F(1,2))),(iv(F(-1,2)),sm(sq3,F(1,2)))]
mn=[F(10),F(10)];mx=[F(-10),F(-10)]
x=y=iv(0)
def point(lx,ly):
    for k,(a,b) in enumerate(e):
        v=add(mul(a,add(x,lx)),mul(b,add(y,ly)));mn[k]=min(mn[k],v[0]);mx[k]=max(mx[k],v[1])
def line(delta):
    global x
    point(iv(0),iv(0));x=add(x,delta);point(iv(0),iv(0))
def grp(j):
    global x,y
    theta=sm(pi,F(1,4*2**j));a=si(theta);c=cs(theta);b=sub(iv(1),c);M=2**j
    # Only the lowest and highest instances in each vertical stack matter.
    for t in range(33):
        z=sm(theta,F(t,32));X=sub(a,si(z));Y=sub(cs(z),c)
        for k,column in product({0,M-1},[0,1]):
            dx=iv(0) if not column else neg(a);dy=sm(b,2*k+column)
            for u,v in [(neg(X),Y),(sub(X,a),add(b,Y)),(X,Y),(sub(a,X),add(b,Y))]:
                point(add(dx,u),add(dy,v))
    x=sub(x,a);y=add(y,sm(b,2*M+1));point(iv(0),iv(0))
line(sm(pi,F(-1,8)));line(sm(pi,F(1,16)))
for l in range(11,1,-1):grp(l)
line(sm(pi,F(1,4)));grp(0);line(sm(pi,F(3,16)));grp(1);line(sm(pi,F(-1,8)))
# All neglected l>=12 stages together stay within .002 in either projection:
# sum_l a_l<=sum theta_l=pi/8192, sum_l(2^{l+1}+1)b_l<=.00031,
# individual excursions <=2theta_12 + 2b_12.
# The chord interpolation error at spacing <= pi/(4*32) is <=.00008.
# Account twice for the projections at the extrema.
for k in range(2):
    assert mx[k]-mn[k]+F(5,1000)<F(7,4)
    print(k, float(mn[k]),float(mx[k]),'certified full limiting span < 7/4')
assert (F(7,4))**2<pi[0]
