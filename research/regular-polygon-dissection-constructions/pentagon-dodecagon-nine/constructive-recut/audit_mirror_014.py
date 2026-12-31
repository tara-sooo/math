"""Exact 64.213% mirror excursion at tau=(5-sqrt(3))/4, and a fixed-excursion obstruction.
This does not exclude either the phase itself or the 5-to-12 dissection problem.
Run alongside audit_7201_corridor.py: python audit_mirror_014.py <project_root>.
"""
from audit_7201_corridor import R,H,A,rings,shared
from itertools import combinations
from collections import deque
def interval(p,a):
 return min(x[a] for x in p),max(x[a] for x in p)
def maybe_curve(p,q):
 for n in (0,1):
  a,b=interval(p,n);c,d=interval(q,n)
  if b<c or d<a:return False
 return True
def diff(z,a,b):
 return A.sn(z-a),A.sn(z-b)
def contains(p,x):
 w=0
 for a,b in A.edges(p):
  u,v=diff(x[1],a[1],b[1]);f=A.orient(a,b,x)
  if u>=0 and v<0 and f>0:w+=1
  if v>=0 and u<0 and f<0:w-=1
 return w!=0
def main():
 sc='0140000000';ta=(5*R.ONE-R.r3)/4
 aa,bb=R.variants(R.cells(7,ta),0,1);s=dict(zip('ABCDEFGHIJ',aa));t=dict(zip('ABCDEFGHIJ',bb));g={};iv={}
 for i,k in enumerate(s):
  g[k]=list(R.matches(s[k],t[k]))[int(sc[i])];iv[k]=R.inverse(g[k]);assert R.prod(g[k],iv[k])==R.E
 p,q,xs,ys=R.make((s,t,g,iv),'JBCH',2);assert q[2]==-1
 Z,W=map(H.poly,xs);assert set(R.poly(g['H'],Z))==set(ys[-1]);assert 6421*R.ONE<10000*H.twice(Z)/H.twice(s['H'])<6422*R.ONE
 X={i:([H.poly(s[i])] if i not in 'BH' else H.remove([H.poly(s[i])],W if i=='B' else Z)) for i in s}
 X['J'].append(Z);X['C'].append(W)
 Y={k:[H.poly(R.poly(g[k],P))for P in X[k]] for k in X}
 for pts,parent in [(X,H.pent),(Y,H.D)]:A.covers(A.regular(parent,len(parent)),[p for v in pts.values() for p in v])
 rX={k:rings(ps)for k,ps in X.items()};rY={k:rings(ps)for k,ps in Y.items()}
 for r in (rX,rY):
  assert all(len(r[k])=={'B':2,'H':3}.get(k,1) and all(len(z)==1 and H.twice(z[0])>0 for z in r[k]) for k in r)
 print('Sqrt(3) phase 014: 64.213% synchronized H, disks B/C/F/H/I/J:',[len(rX[k]) for k in 'BCFHIJ'],flush=True)

 from functools import lru_cache
 old='BCFHIJ';labels='BCFIJ'
 def seg(a,b,c,d):
  v=A.diff(b,a)
  if A.cross(v,A.diff(c,a)) or A.cross(v,A.diff(d,a)):return None
  n=A.dot(v,v);u,w=[A.dot(v,A.diff(pt,a)) for pt in (c,d)]
  lo,hi=max(H.ZERO,min(u,w)),min(n,max(u,w))
  if hi>lo:return tuple((a[0]+k/n*v[0],a[1]+k/n*v[1]) for k in (lo,hi))
 def section(x,y,pp):
  lo,hi=H.ZERO,H.ONE;d=A.diff(y,x)
  for a,b in A.edges(pp):
   n=A.diff(b,a);o=A.cross(n,A.diff(x,a));w=A.cross(n,d)
   if not w:
    if o<0:return None
   elif w>0:lo=max(lo,-o/w)
   else:hi=min(hi,-o/w)
   if lo>hi:return None
  return lo,hi
 # The right island cannot leave old B except through an old cell that touches
 # some positive segment of its boundary and whose B-image is in a target cell.
 # The interior of W within old B is already allocated to C in this proposed extension.
 rr=sorted([r[0] for r in rX['B']],key=lambda ps:max(x for x,y in ps),reverse=True)
 report=[]
 for j in 'CFHIJ':
  for k in old:
   n=H.inter(H.poly(s[j]),H.poly(R.poly(iv['B'],t[k])))
   if not n:continue
   for a,b in A.edges(rr[0]):
    for c,d in A.edges(n):
     e=seg(a,b,c,d)
     if not e:continue
     assert j=='F';x,y=e
     for i in labels:
      if i==j:continue
      h=R.prod(iv[i],g[j]);u,w=tuple(R.ev(h,z) for z in e)
      for u0 in old:assert section(u,w,s[u0]) is None
     report.append((j+k,e))
 assert sorted(k for k,e in report)==['FI','FJ','FJ']
 print('forced F on every old exterior door of right B:',[(j,tuple(round(float(x),10) for x,y in e)) for j,e in report],flush=True)
 def loc(p,z):return min(A.orient(a,b,z) for a,b in A.edges(p))
 old_mats=[[d[k] for k in old] for d in (s,t)]
 occupied=([Z,W],[R.poly(g['J'],Z),R.poly(g['C'],W)])
 M=g,iv
 @lru_cache(None)
 def status(side,z):
  pin=max(loc(u,z) for u in old_mats[side]);bar=max(loc(u,z) for u in occupied[side])
  return -1 if pin<0 or bar>0 else 1 if pin>0 and bar<0 else 0
 @lru_cache(None)
 def allowed(side,z,i,n):
  y=R.ev(M[side][i],z)
  if status(1-side,y)<0:return False
  if not n:return True
  for j in labels:
   if i==j:continue
   a=R.ev(M[1-side][j],y)
   if status(side,a)!=1:continue
   if all(not allowed(side,a,k,n-1) for k in labels if k!=j):return False
  return True
 for name,poly,(a,b,depth) in zip(['right','left'],rr,[(1534569,-173814,2),(891991,-167213,1)]):
  z=a*R.ONE/10**6,b*R.ONE/10**6
  assert contains(poly,z) and all(not A.on(a,b,z) for a,b in A.edges(poly))
  y=R.ev(g['B'],z)
  assert status(0,z)==1 and status(1,y)==1
  assert [i for i in labels if allowed(1,y,i,depth)]==['B']
  print(name,'source rational anchor',a,b,'over 1000000; target forced depth',depth)
 print('Both B lobes have a forced B neighborhood, and no F door can leave the right lobe. Not extendible with the two assigned patches held fixed; not a general nonexistence result.')
if __name__=='__main__':main()
