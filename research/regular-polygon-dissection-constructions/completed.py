import numpy as np
from math import sqrt,pi,cos,sin
from shapely.geometry import Polygon
from shapely.affinity import translate
from shapely.ops import unary_union
h=sqrt(3)/2;b=1+h;d=2*b;L=sqrt(2+4/sqrt(3));u=np.array([0,d]);v=np.array([h*d,d/2]);
H0=np.array([[L,0],[L/2,h*L],[-L/2,h*L],[-L,0],[-L/2,-h*L],[L/2,-h*L]]);R=np.array([[sqrt(3)*L,-1],[1,sqrt(3)*L]])/d; H=Polygon(H0@R.T)
D=Polygon([[-.5,b],[.5,b],[.5+h,.5+h],[b,.5],[b,-.5],[.5+h,-.5-h],[.5,-b],[-.5,-b],[-.5-h,-.5-h],[-b,-.5],[-b,.5],[-.5-h,.5+h]])
centers=[np.zeros(2),u,v]; cell=Polygon(centers)
def gap(P):
 q=cell.difference(unary_union([translate(P,*c) for c in centers]));print('gap',q.geom_type,q.area,list(q.exterior.coords) if q.geom_type=='Polygon' else q);return q
h1=gap(H);d1=gap(D)
from shapely.affinity import scale
h2=scale(h1,xfact=-1,yfact=-1,origin=tuple((u+v)/2));d2=scale(d1,xfact=-1,yfact=-1,origin=tuple((u+v)/2))
print('area gap',h1.area,d1.area,'areas',H.area,D.area)
import shapely
shifts=np.array([i*u+j*v for i in range(-2,3) for j in range(-2,3)])
HD=np.array([translate(D,*s) for s in shifts],object);hgap=np.array([translate(p,*s) for s in shifts for p in [h1,h2]],object);dgap=np.array([translate(p,*s) for s in shifts for p in [d1,d2]],object)
from collections import Counter
N=151; best=(999,None);cnt=Counter();good=[]
for i in range(N):
 for j in range(N):
  s=(i/N-.5)*u+(j/N-.5)*v;hm=translate(H,*(-s));dp=translate(D,*s)
  a=shapely.area(shapely.intersection(hm,dgap));
  if np.any((a>1e-7)&(a<sqrt(3)/4-1e-7)):continue
  c=shapely.area(shapely.intersection(dp,hgap));
  if np.any((c>1e-7)&(c<sqrt(3)/4-1e-7)):continue
  ov=shapely.area(shapely.intersection(hm,HD));k=np.sum(ov>1e-7)+2
  cnt[k]+=1
  if k<best[0]:best=(k,(i,j,s.tolist(),ov[ov>1e-7].tolist()));print('BEST',best,flush=True)
  if k<=5:good.append(s)
print('stats',cnt,'best',best,'good',len(good))
