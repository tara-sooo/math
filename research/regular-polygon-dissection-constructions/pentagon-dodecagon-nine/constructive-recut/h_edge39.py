"""Verifies a positive-width collar of a full old-H edge from a rational path list.
Usage: python3 h_edge39.py BASE EDGE RIBBON_JSON [radial denominator].
This is a partial matching. The old H start/finish sets agree but the paired
quadrilaterals are exchanged, not fixed pointwise. No five-Jordan claim."""
from h_corners39 import *
import json
def replay(edges,den=100000):
 s,t,g,r=case39();H=s['H'];cen=times(ONE/len(H),tuple(sum(z[i]for z in H)for i in (0,1)))
 allx=[];ally=[];marks=[];sumH=ZERO
 for k,rows in edges:
  a,b=H[k],H[(k+1)%len(H)];prev=0;hist=[]
  for l,rr,w,d in rows:
   assert l==prev and l<rr and 0<=l<rr<=10000 and d==2;prev=rr
   v=add(a,times(l*ONE/10000,sub(b,a)));z=add(a,times(rr*ONE/10000,sub(b,a)))
   Z=ccw((v,z,add(z,times(ONE/den,sub(cen,z))),add(v,times(ONE/den,sub(cen,v)))))
   cur=E;seq=[];old='H'
   for i,j in zip(w[::2],w[1::2]):
    out=prod(g[i],cur);seq.append((old,i,j,cur,out));cur=prod(r[j],out);old=j
   assert cur!=E and prod(cur,cur)==E
   Q=poly(cur,Z);assert apart(Q,Z)
   A=[];B=[]
   for P in (Z,Q):
    off=len(allx)
    for old,i,j,v1,v2 in seq:
     x,y=poly(v1,P),poly(v2,P)
     assert contained(x,s[old]) and contained(y,t[j]),(k,l,rr,'domain',old,i,j)
     assert set(poly(g[i],x))==set(y)
     if len(allx)>off:assert set(poly(g[old],x))==set(ally[-1])
     assert all(apart(x,other) for other in allx),(k,l,rr,'source collision',old,i,j)
     assert all(apart(y,other) for other in ally),(k,l,rr,'target collision',old,i,j)
     allx.append(x);ally.append(y);marks.append((old,i,j))
    A.append(allx[off]);B.append(ally[-1])
   assert set(poly(g['H'],A[0]))==set(B[1]) and set(poly(g['H'],A[1]))==set(B[0])
   sumH+=twice(Q)+twice(Z);hist.append((w[0],w[-2]))
   print('edge',k,'rational interval',l,rr,'verified',w,len(seq),flush=True)
  assert prev==10000;print('complete closed positive collar',k,'labels',hist,flush=True)
 print('EXACT_PARTIAL_EDGES',[k for k,rows in edges],'radial_fraction',1,den,'source micropolygons',len(allx),'target micropolygons',len(ally),'H_matched_area',float(sumH/2),'H_area_fraction',float(sumH/twice(H)),'NOT_A_DISSECTION',flush=True)
 return allx,ally,marks
if __name__=='__main__':
 import sys
 k=int(sys.argv[2]);r=json.load(open(sys.argv[3]));replay([(k,r)],int(sys.argv[4])if len(sys.argv)>4 else 100000)

