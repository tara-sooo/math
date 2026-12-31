"""Exact packing audit from all nine supplied polygons and rigid isometries.
If five polygons are supplied, only the four unchanged 7101 polygons A,D,E,G
are reinstated. Ear triangulation and exact boundary cancellation recover the
uncovered components without the clipping or support choices in discovery.
Usage: python3 audit_all9_transfers.py BASE input.json
"""
import sys,json
from pathlib import Path
from collections import Counter,defaultdict
from fractions import Fraction
from functools import cmp_to_key,lru_cache
argv=sys.argv[:]
sys.path.insert(0,str(Path(__file__).resolve().parent))
import audit_nine_gap as U
H,A=U.H,U.A
def dec(v):return H.K(v[0],tuple(map(tuple,v[1])))
def pt(p):return tuple(map(dec,p))
def row(p):return tuple(map(pt,p))
def between(a,b,x):return not (x<min(a,b)or max(a,b)<x)
def on(a,b,p):
 return between(a[0],b[0],p[0])and between(a[1],b[1],p[1])and A.orient(a,b,p)==0
ov=A.overlap
def overlap(a,b,c,d):
 if any(max(a[i],b[i])<min(c[i],d[i]) or max(c[i],d[i])<min(a[i],b[i]) for i in (0,1)):return False
 return ov(a,b,c,d)
A.on=on;A.overlap=overlap;A.orient=lru_cache(36000)(A.orient)
def earclip(p):
 p=list(U.clean(A.simple_ccw(p)));tri=[]
 while len(p)>3:
  for i,b in enumerate(p):
   a,c=p[i-1],p[(i+1)%len(p)]
   if A.orient(a,b,c)<=0:continue
   if any(v not in (a,b,c)and min(A.orient(a,b,v),A.orient(b,c,v),A.orient(c,a,v))>=0 for v in p):continue
   tri.append((a,b,c));p.pop(i);break
  else:raise ValueError('no nondegenerate simple polygon ear')
 assert A.orient(*p)>0
 tri.append(tuple(p));return tri
def sep(t,u):
 return any(all(A.orient(a,b,v)<=0 for v in q)for p,q in ((t,u),(u,t))for a,b in A.edges(p))
def gaps(P,ps):
 # Indices make cancellation exact and forbid losing coinciding subdivisions.
 rings=[P]+ps;vertices=list(dict.fromkeys(p for r in rings for p in r));net=Counter()
 for j,r in enumerate(rings):
  sign=1 if j==0 else -1
  for a,b in A.edges(r):
   e=A.diff(b,a);cut=sorted((A.dot(A.diff(p,a),e),i)for i,p in enumerate(vertices)if A.on(a,b,p))
   for (_,i),(_,k) in zip(cut,cut[1:]):net[min(i,k),max(i,k)]+=sign if i<k else -sign
 assert all(abs(v)<=1 for v in net.values())
 es={(a,b) if n>0 else (b,a)for (a,b),n in net.items()if n}
 outs=defaultdict(list);ins=defaultdict(list)
 for a,b in es:outs[a].append(b);ins[b].append(a)
 assert sorted(outs)==sorted(ins) and all(len(outs[i])==len(ins[i]) for i in outs)
 def half(v):return 0 if v[1]>H.ZERO or(not v[1] and v[0]>H.ZERO)else 1
 def cmp(x,y):
  hr=half(x)-half(y)
  if hr:return hr
  z=A.cross(x,y).sign();return -z
 nxt={}
 for b in outs:
  vv=vertices[b];d=outs[b]
  if len(d)==1:nxt[ins[b][0],b]=(b,d[0]);continue
  # Free interior is on the left. Pair each arriving edge with the departing
  # ray immediately clockwise of its reverse; in/out rays strictly alternate.
  fixed=set(d);allp=sorted(d+ins[b],key=cmp_to_key(lambda i,j:cmp(A.diff(vertices[i],vv),A.diff(vertices[j],vv))))
  for n,t in enumerate(allp):
   if t in fixed:continue
   k=allp[n-1];assert k in fixed;nxt[t,b]=(b,k)
 assert set(nxt)==set(nxt.values())==es
 rr=[]
 while nxt:
  h=e=next(iter(nxt));r=[]
  while e in nxt:r.append(vertices[e[0]]);e=nxt.pop(e)
  assert e==h
  r=U.clean(r);assert A.algebraic_area2(r)>H.ZERO and len(set(r))==len(r)
  rr.append(A.simple_ccw(r))
 A.covers(P,ps+rr);return rr
def run(f):
 j=json.loads(Path(f).read_text());data=U.R.R.setup('7101','0030000000');sx,tx,g,iv=data
 src={k:A.simple_ccw(row(p))for k,p in j['source'].items()};tar={k:A.simple_ccw(row(p))for k,p in j['target'].items()};G={}
 for k,(o,r,n) in j['motions'].items():G[k]=H.Motion(pt(o),pt(r),n)
 assert set(src)==set(tar)==set(G)
 if len(src)==5:assert set(src)==set('BCFIJ')
 else:assert set(src)==set('ABCDEFGHIJ')-{'H'}
 for k in 'ADEG':
  if k not in src:src[k]=A.simple_ccw(sx[k]);tar[k]=A.simple_ccw(tx[k]);G[k]=H.Motion(*g[k])
 print('packing records supplied',len(j['source']),'and old-record fallbacks',9-len(j['source']),flush=True)
 assert len(src)==len(tar)==len(G)==9
 for k in src:
  mv=U.rdata(G[k]);new=A.simple_ccw(tuple(mv(p)for p in src[k]))
  assert set(new)==set(tar[k]) and U.area([new])==U.area([tar[k]])
  # Require cyclic agreement, not a mere point-set congruence.
  n=tar[k].index(new[0]);assert tuple(tar[k][n:]+tar[k][:n])==new
 P,Q=A.regular(H.pent,5),A.regular(H.D,12);assert not A.sn(A.algebraic_area2(P)-6)and not A.sn(A.algebraic_area2(Q)-6)
 rem=[]
 for p,ss in ((P,src),(Q,tar)):
  ts=[]
  for r in ss.values():
   assert all(A.orient(a,b,v)>=0 for a,b in A.edges(p)for v in r)
   tt=earclip(r);assert U.area(tt)==U.area([r])
   assert all(sep(t,u)for t in tt for u in ts)
   ts+=tt
  rr=gaps(p,list(ss.values()));assert U.area(list(ss.values()))+U.area(rr)==3*H.ONE
  print('gap pieces (sides, area):',[(len(z),round(float(U.area([z])),12))for z in rr],flush=True)
  rem.append(U.area(rr))
 assert rem[0]==rem[1]==dec(j['remaining']) and rem[0]>H.ZERO
 print('verified nine whole pieces; remaining',float(rem[0]),'from',Path(f).name,flush=True)
if __name__=='__main__':run(argv[2])
