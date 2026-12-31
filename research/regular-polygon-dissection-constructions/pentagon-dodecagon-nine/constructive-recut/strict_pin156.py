"""One new actual candidate fifth motion; this is not a complete 9-piece dissection."""
import sys,os,json
from pathlib import Path
root=Path(os.environ.get('PD9_BASE',Path(__file__).resolve().parent.parent));sys.path[:0]=[str(root/'orbit'),str(root/'recut'),str(root)]
from poses import *
from boundaries import arrangement,boundary
from geometry import cos36,sin36,ONE,ZERO,r2,r3,r5,q
from collections import defaultdict
def lin(r,z):
 x,y=r;a,b=z;return x*a-y*b,y*a+x*b
def app(g,z):
 o,r,s=g;w=z if s==1 else(z[0],-z[1]);return add(o,lin(r,w))
def iv(g):
 o,r,s=g;v=r[0],-s*r[1];w=app(((ZERO,ZERO),v,s),o);return((-w[0],-w[1]),v,s)
def ap(g,p):return tuple(app(g,z)for z in (p if g[2]>0 else p[::-1]))
def noflat(p):
 p=list(dict.fromkeys(p));change=True
 while len(p)>2 and change:
  change=False
  for i in range(len(p)):
   if not det(sub(p[i],p[i-1]),sub(p[(i+1)%len(p)],p[i])):
    p.pop(i);change=True;break
 return tuple(p)if len(p)>2 and twice(tuple(p))else()
def cr(a,b,c):return det(sub(b,a),sub(c,a))
def on(a,b,p):return not cr(a,b,p) and dot(sub(p,a),sub(p,b)).sign()<=0
def crosses(a,b,c,d):
 s,t=cr(a,b,c).sign(),cr(a,b,d).sign();u,v=cr(c,d,a).sign(),cr(c,d,b).sign()
 return (s*t<0 and u*v<0)or any([on(a,b,c),on(a,b,d),on(c,d,a),on(c,d,b)])
def certify_union(ps):
 ps=[noflat(ccw(p)) for p in ps if p];ps=[p for p in ps if p];assert all(twice(p).sign()==1 for p in ps)
 for i,p in enumerate(ps):
  for q in ps[:i]:assert not clip(p,q)
 n,ee=boundary(*arrangement(ps),range(len(ps)));assert n==1
 dd=dict(ee);assert len(dd)==len(ee) and len(set(dd.values()))==len(dd)
 pol=[ee[0][0]];pt=pol[0]
 while len(pol)<=len(ee):
  pt=dd.pop(pt)
  if pt==pol[0]:break
  pol.append(pt)
 assert not dd and pt==pol[0]and len(pol)==len(ee);pp=tuple(pol);assert twice(pp)==sum((twice(x)for x in ps),ZERO)
 # Exact no-nonincident-contact incl. tangencies. Unique simple closed boundary, positive orientation and area.
 E0=list(edges(pp))
 for i,(a,b)in enumerate(E0):
  for k,(c,d)in enumerate(E0[:i]):
   if i-k not in (1,len(E0)-1):assert not crosses(a,b,c,d)
 return pp,twice(pp)/2
def cutline(p,a,b):
 if not p:return ()
 out=[];e=sub(b,a)
 for u,v in edges(p):
  z=det(e,sub(u,a));w=det(e,sub(v,a));sg=z.sign();tt=w.sign()
  if sg>=0:out.append(u)
  if sg*tt<0:out.append(add(u,times(z/(z-w),sub(v,u))))
 return noflat(tuple(out))
def minusConv(p,q):
 # exact decomposition of interior remainder outside the closed convex target, preserving its area
 if not clip(p,q):return[p]
 out=[];cur=p
 for a,b in edges(ccw(q)):
  if not cur:break
  neg=cutline(cur,b,a)
  if neg:out.append(neg)
  cur=cutline(cur,a,b)
 assert twice(p)==twice(cur)+sum((twice(z)for z in out),ZERO)
 return out
def covers(src,tgt,G):
 # Each convex source old cell gets entirely covered by preimages of all convex target cells under the five moves.
 pre=[ccw(ap(iv(g),q))for g in G for q in tgt];peak=0
 for p in src:
  rr=[ccw(p)]
  for q in pre:
   rr=[r for z in rr for r in minusConv(z,q)];peak=max(peak,len(rr))
   if not rr:break
  assert not rr
 return peak
def main():
 for tag,AA,BB,MM in instances():
  if tag=='7101':break
 H,J=MM[7][0],MM[9][0];P=set(AA[7])&set(AA[9]);X,= [p for p in P if app(H,p)==app(J,p)];Y=app(J,X);assert X in AA[7]and X in AA[9]and Y in BB[7]and Y in BB[9]
 # cos24, sin24 are 60-36 degrees. Thus rotation by 156=180-24.
 rr=(-(cos36+r3*sin36)/2,(r3*cos36-sin36)/2);assert dot(rr,rr)==ONE;f=(sub(Y,lin(rr,X)),rr,1);assert app(f,X)==Y and all(f!=g for poses in MM for g in poses)
 G=[MM[i][3 if i==2 else 0]for i in (1,2,5,8)]+[f];src=[AA[i]for i in (1,2,5,7,8,9)];tgt=[BB[i]for i in (1,2,5,7,8,9)]
 fragment={};H0={};poses9=[(a,b)for a in(7,9)for b in(7,9)]
 for i,j in poses9:
  p=clip(AA[i],ap(iv(f),BB[j]));q1=clip(ap(f,AA[i]),BB[j]);assert (twice(p)if p else ZERO)==(twice(q1)if q1 else ZERO)
  if p:
   H0[i,j]=noflat(ccw(p)); assert set(ap(f,H0[i,j]))==set(noflat(ccw(q1)))
 p,ar=certify_union(list(H0.values()));q1,aq=certify_union([ap(f,z)for z in H0.values()]);assert ar==aq and set(ap(f,p))==set(q1)
 assert set(H0)=={(7,7),(9,7),(9,9)}
 print('old H->H, J->H, J->J areas',[(ij,float(twice(z)/2))for ij,z in H0.items()]);print('single new Jordan patch',len(p),float(ar),float(twice(AA[7])/2),float(twice(AA[9])/2));print('X,Y',tuple(map(float,X)),tuple(map(float,Y)),flush=True)
 if '--admit' in sys.argv:
  pp=[]
  for i in (1,2,5,7,8,9):
   for j in (1,2,5,7,8,9):
    q=clip(AA[i],ap(iv(f),BB[j]))
    if q:pp.append(q)
  adm,ar2=certify_union(pp);print('admission connected single Jordan',len(adm),float(ar2),flush=True)
 if '--coverage' in sys.argv:
  s0=covers(src,tgt,G);s1=covers(tgt,src,[iv(g)for g in G]);print('exact one-step coverage positive, maximal subtraction counts',s0,s1,flush=True)
 if '--dump' in sys.argv:
  dump=lambda x:x # field representation is itself a JSON-ready pair
  with open(Path(__file__).resolve().parent/'pin156_exact.json','w')as fp:json.dump(dict(tag=tag,selector='0030000000',pin_source=X,pin_target=Y,new_move=f,piece_source=p,piece_target=q1,area=ar,subareas={str(i):twice(a)/2 for i,a in H0.items()}),fp,separators=(',',':'))
if __name__=='__main__':main()
