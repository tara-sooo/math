"""Validate five mutually compatible Jordan bodies reaching all four open H corner wedges,
source and target, at row7 phase 39/50. Does NOT fill either parent.
Usage: python3 core_skeleton_exact.py BASE core_candidate39.json
Only stdlib, h_corners39.py, h_identity39.py, and the original BASE orbit/recut.
The edge-chain test for positive oriented triangles with a simple outer polygon
is the winding-number proof that every supplied triangulation exactly covers its piece.
"""
from h_corners39 import *
from collections import Counter
from itertools import combinations
import json
def vec(c,k):return tuple(x*k for x in c)
def sgn(a,b,c):return det(sub(b,a),sub(c,a)).sign()
def centroid(v):return vec(tuple(sum(q[j]for q in v)for j in (0,1)),ONE/len(v))
def strict_box_apart(A,B):return A[2]<B[0] or A[0]>B[2] or A[3]<B[1] or A[1]>B[3]
def segdis(a,b,c,d):
 if strict_box_apart(box((a,b)),box((c,d))):return True
 v=sgn(a,b,c)*sgn(a,b,d);w=sgn(c,d,a)*sgn(c,d,b)
 if v>0 or w>0:return True
 if v<0 and w<0:return False
 # Endpoints may share a projection but not lie on the other closed segment.
 for h,j,z in ((a,b,c),(a,b,d),(c,d,a),(c,d,b)):
  if not sgn(h,j,z) and dot(sub(z,h),sub(z,j)).sign()<=0:return False
 return True
def jordan(v):
 n=len(v);assert n>=3 and len(set(v))==n and twice(v)>0
 for j in range(n):
  a,b,c=v[j-1],v[j],v[(j+1)%n];assert sgn(a,b,c) or dot(sub(b,a),sub(c,b))>0,('bend',j)
  for h in range(j+2,n):
   if j==0 and h==n-1:continue
   assert segdis(v[j],v[(j+1)%n],v[h],v[(h+1)%n]),('cross',j,h)
def tritest(v,ts):
 n=len(v);C=Counter();out=[];assert len(ts)==n-2
 for inds in ts:
  T=tuple(v[j]for j in inds);assert len(T)==3 and twice(T)>0,('nonCCW',inds)
  for a,b in edges(tuple(inds)):
   if C[b,a]:C[b,a]-=1
   else:C[a,b]+=1
  out.append(T)
 assert +C==Counter(edges(tuple(range(n))))
 return out
def proof(f):
 d=json.load(open(f));den=d['D'];s,t,g,r=case39();ks='BCFIJ';fixed='ADEG';special=defaultdict(dict);h=s['H']
 def reg(k,key,P):
  for i,z in enumerate(P):special[k][tuple([*key,i])]=z
 def S(k,x,n):return tuple(add(x,vec(sub(z,x),ONE/n))for z in k)
 for k in ks:reg(k,['N',k],S(s[k],centroid(s[k]),25))
 # g_H is as selected by the base, no floating fit used by the verifier.
 word0=d.get('source_corner_labels','JBBB');word1=d.get('target_corner_labels','BBBI');assert len(word0)==len(word1)==4 and set(word0+word1)<=set(ks)
 for j,z in enumerate(h):
  Q=(z,add(z,vec(sub(h[j-1],z),ONE/1000)),add(z,vec(sub(h[(j+1)%4],z),ONE/1000)))
  reg(word0[j],['S',j],Q);reg(word1[j],['T',j],tuple(ev(r[word1[j]],ev(g['H'],v))for v in Q))
 # The correct cyclic order is not guessed. The auxiliary discovery coordinates only identify an
 # element of a finite, explicitly constructed exact vertex list when an old polygon's first
 # vertex has changed with phase. Reassociation below does not enter any geometric predicate.
 matched={}
 for k in ks:
  st=dict(special[k]);matched[k]={}
  for old in ks+'H':
   for j,z in enumerate(s[old]):st[('BS',old,j)]=z
   for j,z in enumerate(t[old]):st[('BT',old,j)]=ev(r[k],z)
  for key,x,y in d['anchors'][k]:
   key=tuple(key);pref=key[:-1];possible=[z for tok,z in st.items()if tok[:-1]==pref and abs(float(z[0])-x)<2e-8 and abs(float(z[1])-y)<2e-8]
   assert len(possible)==1,(k,key,x,y)
   matched[k][key]=possible[0]
 P={};T={};out={};n0=0
 for k in ks:
  def vtx(a):
   if a[0]=='R':return (a[1]*ONE/den,a[2]*ONE/den)
   if a[0]=='L':
    x,y=matched[k][tuple(a[1])],matched[k][tuple(a[2])];return add(x,vec(sub(y,x),a[3]*ONE/den))
   return matched[k][tuple(a)]
  v=tuple(vtx(a)for a in d['rings'][k]);jordan(v);tri=tritest(v,d['tris'][k]);P[k]=v;T[k]=tri;out[k]=[poly(g[k],p)for p in tri]
  assert all(set(poly(r[k],q))==set(p)for p,q in zip(tri,out[k]))
  assert contained(v,ccw(pent)) and contained(poly(g[k],v),ccw(D)),('outside parent',k)
  assert all(apart(p,s[j])and apart(q,t[j])for p,q in zip(tri,out[k]) for j in fixed),('overlaps fixed',k)
  for key in set(tok[:-1]for tok in special[k]):
   vv=[special[k][(*key,j)] for j in range(sum(z[:-1]==key for z in special[k]))]
   # Use half the original wedge depth, keeping its vertex and both full incident angular sides.
   # Native old body is a 1:50 linear inner copy about the native vertex barycenter.
   a=vv[0] if key[0] in 'ST' else centroid(vv);Q=tuple(ccw(S(vv,a,2)))
   area=sum((twice(clip(Q,p))for p in tri if not apart(Q,p)),ZERO)
   assert area==twice(Q),('missing positive wedge/core',k,key,float(area),float(twice(Q)))
   n0+=1
  print('strict Jordan',k,'vertices',len(v),'positive triangles',len(tri),'anchors',len(set(z[:-1]for z in special[k])),'area',float(twice(v)/2),flush=True)
 for a,b in combinations(ks,2):
  assert all(apart(p,q)for p in T[a]for q in T[b]),('source overlap',a,b)
  assert all(apart(p,q)for p in out[a]for q in out[b]),('target overlap',a,b)
 # Nonzero in both parents and not a dissection.
 area=sum((twice(p)/2 for p in P.values()),ZERO);total=sum((twice(s[k])/2 for k in ks+'H'),ZERO)
 assert area>0 and area<total and n0==13
 print('EXACT_PARTIAL_5_JORDAN_BODIES no complete cover; all 5 native cores have width scale 1/50; all 8 H corner wedges (four per side) have width scale 1/2000; areas',float(area),float(total),'fraction',float(area/total),flush=True)
 return s,t,g,P,area,total
if __name__=='__main__':
 s,t,g,polys0,ar,tot=proof(sys.argv[2])
 if len(sys.argv)>4 and sys.argv[3]=='--svg':
  from render_bodies import render
  render(s,t,g,polys0,ar,tot,sys.argv[4])
