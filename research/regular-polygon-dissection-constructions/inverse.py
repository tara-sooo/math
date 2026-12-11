"""Exploratory forced-set closure for four lattice translations + one new isometry.
All geometry here is floating point, no rejection is a theorem.
"""
from math import sqrt,cos,sin,pi
import numpy as np
from shapely.geometry import Polygon
from shapely.affinity import translate, affine_transform
from shapely.ops import unary_union
from collections import Counter
import json
from shapely import set_precision
from shapely.errors import GEOSException
h=sqrt(3)/2;b=1+h;d=2*b;L=sqrt(2+4/sqrt(3));t=L/d
u=np.array([0,d]);v=np.array([h*d,b]);s=-(u+v)/2
H=Polygon([(2,t),(1-h*t,2*h+t/2),(-1-h*t,2*h-t/2),(-2,-t),(-1+h*t,-2*h-t/2),(1+h*t,-2*h+t/2)])
e=.5+h;D=Polygon([(-.5,b),(.5,b),(e,e),(b,.5),(b,-.5),(e,-e),(.5,-b),(-.5,-b),(-e,-e),(-b,-.5),(-b,.5),(-e,e)])
HG=np.array([(1-h*t,2*h+t/2),(1+h*t,d-2*h+t/2),(h*d-2,b-t)])
DG=np.array([(.5,b),(e,b+.5),(e,b-.5)])
A=unary_union([Polygon(DG+s),Polygon(-DG-s)]);B=unary_union([Polygon(HG+s),Polygon(-HG-s)])
shifts=[s+i*u+j*v for i,j in [(0,0),(0,1),(1,0),(1,1)]]
P=[H.intersection(translate(D,*q)) for q in shifts];Q=[translate(p,*(-q)) for p,q in zip(P,shifts)]
assert abs(sum(p.area for p in P)+A.area-H.area)<1e-8
assert abs(sum(q.area for q in Q)+B.area-D.area)<1e-8

def image(p,M,z):return set_precision(affine_transform(p,[*M[0],*M[1],*z]),1e-9)

def closure(M,z,steps=5,tol=1e-7):
 g=lambda p:image(p,M,z);gi=lambda p:image(p,M.T,-M.T@z)
 W=H.intersection(gi(D));X=unary_union([A,gi(B)]);leak=X.difference(W).area
 if leak>tol:return 0,leak,X.area
 for k in range(1,steps+1):
  GX=g(X);Y=unary_union([X]+[gi(translate(X.intersection(p),*(-q))) for p,q in zip(P,shifts)]+[translate(GX.intersection(p),*q) for p,q in zip(Q,shifts)])
  leak=Y.difference(W).area
  if leak>tol:return k,leak,Y.area
  if Y.difference(X).area<tol:return -1,leak,Y.area
  X=Y
 return -2,X.difference(W).area,X.area

def main():
 results=Counter();best=[];N=180
 for det in [1,-1]:
  for i in range(N):
   a=2*pi*i/N;M=np.array([[cos(a),-det*sin(a)],[sin(a),det*cos(a)]])
   for x,y in [(0.,0.)]+[(x,y) for x in [-.3,0,.3] for y in [-.3,0,.3] if x or y]:
    try:r=closure(M,np.array([x,y]))
    except GEOSException:results["geometry_error"]+=1;continue
    results[r[0]]+=1
    if r[0]<0:best.append([det,i,x,y,*r]);print('survives',best[-1],flush=True)
 print('FINAL',json.dumps(dict(hist=dict(results),surviving=best)))
if __name__=='__main__':main()
