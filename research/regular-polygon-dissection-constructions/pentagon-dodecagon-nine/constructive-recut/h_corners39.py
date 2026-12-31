"""Exact four-corner two-cycle routing and mutual exclusivity, row7 tau=39/50.
Each old-H corner contributes its complete local wedge to first order: the
whole triangle cut at fraction 1/N along BOTH neighboring edges is used.
Also used is its image by the involutory H return. This is a partial match,
not a nine-piece dissection, and does not claim connected final color sets.
Run: python3 h_corners39.py BASE [N, default 1000].
"""
from h_identity39 import *
from field import bounds,SCALE
from functools import lru_cache
WORDS=('JBIJCJIBJIBFIJBIFIBFBH','BFIJBIFJBIFIBFIFIJBIFIBH','BFBJBIFJBIFIBFIFIJCJBIBFIJBIBFBH','BIFJCIBJBIFIFJCIBFIFCBIFBCIH')
@lru_cache(None)
def bound(z):
 scale=10**12;den=z[0]*SCALE
 x=sum(w*bounds[i][0 if w>0 else 1] for i,w in z[1]);y=sum(w*bounds[i][1 if w>0 else 0] for i,w in z[1])
 return scale*x//den,-(-scale*y//den)
@lru_cache(None)
def box(p):
 return tuple([min(bound(z[j])[0]for z in p)for j in (0,1)]+[max(bound(z[j])[1]for z in p)for j in (0,1)])
def apart(a,b):
 A,B=box(a),box(b)
 if A[2]<=B[0] or A[0]>=B[2] or A[3]<=B[1] or A[1]>=B[3]:return True
 return any(all(det(sub(v,u),sub(z,u)).sign()<=0 for z in q) for p,q in ((a,b),(b,a))for u,v in edges(p))
def contained(p,P):return all(det(sub(v,u),sub(z,u)).sign()>=0 for u,v in edges(P) for z in p)
def verify(n=1000):
 assert n>2
 s,t,g,r=case39();src=[];dst=[];H0=s['H'];used=ZERO
 for k,w in enumerate(WORDS):
  u=E;triples=[];old='H'
  for i,j in zip(w[::2],w[1::2]):
   v=prod(g[i],u);triples.append((old,i,j,u,v));u=prod(r[j],v);old=j
  h=u;assert h!=E and prod(h,h)==E
  z=H0[k];p=ccw((z,add(z,times(ONE/n,sub(H0[k-1],z))),add(z,times(ONE/n,sub(H0[(k+1)%len(H0)],z)))))
  assert twice(p)>0
  q=poly(h,p);assert apart(p,q)
  assert set(poly(h,q))==set(p)
  start=[];end=[]
  for Z in (p,q):
   m=len(src)
   for old,i,j,u,v in triples:
    X,Y=poly(u,Z),poly(v,Z)
    assert contained(X,s[old]) and contained(Y,t[j]),(k,'route containment',old,i,j,n)
    assert set(poly(g[i],X))==set(Y)
    if len(src)>m:assert set(poly(g[old],X))==set(dst[-1])
    assert all(apart(X,vv) for vv in src),(k,'source overlap',i,j,n)
    assert all(apart(Y,vv) for vv in dst),(k,'target overlap',i,j,n)
    src.append(X);dst.append(Y)
   start.append(src[m]);end.append(dst[-1])
  assert set(poly(g['H'],start[0]))==set(end[1]) and set(poly(g['H'],start[1]))==set(end[0])
  used+=2*twice(p);print('corner',k,'fraction',f'1/{n}','full incident wedge','word',w,'g_H-correspondence: swapped triangles','orientation preserving return',h[2]==1,flush=True)
 print('EXACT_EQUIVALENT_H_SUBSETS',len(src),'source triangles,',len(dst),'target triangles; source labels at corners',''.join(w[0]for w in WORDS),'target labels at corners',''.join(w[-2]for w in WORDS),'H_share',float(used/twice(H0)),'not a five-Jordan completion.',flush=True)
 return src,dst
if __name__=='__main__':verify(int(sys.argv[2])if len(sys.argv)>2 else 1000)

