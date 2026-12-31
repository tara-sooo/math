"""Exact audit and admissible C corridors after the JBCH regular-hexagon exchange.
Run with Python 3.10+ under constructive-recut or pass the project root.
The tests validate a 7.045% partial exchange, not five connected pieces or nine.
"""
import sys
from pathlib import Path
from collections import defaultdict,deque
base=Path(sys.argv[1]).resolve() if len(sys.argv)>1 else Path(__file__).resolve().parent.parent
sys.path.insert(0,str(base/'constructive-recut'))
sys.argv=[sys.argv[0],str(base)]
import return_exact as R, check_positive_patches as H, audit_positive_geometry as A
def trimmed(p,cut):
 z=[H.poly(p)]
 for h in cut:z=H.remove(z,h)
 return z
def rings(parts):
 pts=list(dict.fromkeys(p for q in parts for p in q));inc=defaultdict(list)
 for i,r in enumerate(parts):
  for a,b in A.edges(A.simple_ccw(r)):
   v=A.diff(b,a);seq=sorted((A.dot(A.diff(x,a),v),j)for j,x in enumerate(pts)if A.on(a,b,x))
   for (_,j),(_,k) in zip(seq,seq[1:]):inc[min(j,k),max(j,k)].append((i,j,k))
 adj=[{i} for i in range(len(parts))]
 for vv in inc.values():
  assert len(vv) in (1,2)
  if len(vv)==2:
   (i,j,k),(u,v,w)=vv;assert (v,w)==(k,j);adj[i].add(u);adj[u].add(i)
 todo=set(range(len(parts)));res=[]
 while todo:
  grp={next(iter(todo))}
  for _ in adj:grp.update(set.union(*(adj[k]for k in grp)))
  todo-=grp;bd=[(j,k)for vs in inc.values() if len(vs)==1 for i,j,k in vs if i in grp]
  E=dict(bd);assert len(E)==len(bd)==len(set(E.values())) and set(E)==set(E.values())
  cyc=[]
  while E:
   k=h=next(iter(E));p=[]
   while k in E:p.append(pts[k]);k=E.pop(k)
   assert k==h;A.simple_ccw(p);cyc.append(tuple(p))
  res.append(cyc)
 return res
def vertex_distance(p,a,b):
 d=A.diff(b,a);v=A.diff(p,a);t=A.dot(v,d);n=A.dot(d,d)
 v=(a if t.sign()<=0 else b if (t-n).sign()>=0 else tuple(a[j]+t/n*d[j] for j in (0,1)))
 z=A.diff(v,p);return A.dot(z,z),p,v
def shared(a,b,c,d):
 v=A.diff(b,a)
 if A.cross(v,A.diff(c,a)) or A.cross(v,A.diff(d,a)):return None
 u=A.dot(v,A.diff(c,a));w=A.dot(v,A.diff(d,a));n=A.dot(v,v)
 lo,hi=max(H.ZERO,min(u,w)),min(n,max(u,w))
 if hi>lo:return tuple(a[j]+(lo+hi)/(2*n)*v[j] for j in (0,1))
def main():
 words='JBCH'
 s,t,g,iv=data=R.setup('7201','0130000000')
 v,q,xs,ys=R.make(data,words,6)
 assert len(v)==6 and g['H']==next(iter(R.matches(s['H'],t['H'])))
 assert 704*R.ONE<10000*R.twice(v)/R.twice(s['H'])<705*R.ONE
 old='H';lost=defaultdict(list);gain=defaultdict(list)
 for i,j,x in zip(words[::2],words[1::2],xs):
  lost[old].append(H.poly(x));gain[i].append(H.poly(x));old=j
 X={k:trimmed(s[k],lost[k])+gain[k] for k in 'ABCDEFGHIJ'}
 a=[];b=[]
 for k,polys in X.items():
  (u,w),(x,y),f=g[k];u1=(x,-f*y);u2=(y,f*x)
  assert A.sn(A.dot(u1,u1)-1)==A.sn(A.dot(u2,u2)-1)==A.sn(A.dot(u1,u2))==0
  for P in polys:
   a.append(P);b.append(tuple((u+A.dot(u1,z),w+A.dot(u2,z)) for z in P))
 A.covers(A.regular(H.pent,5),a);A.covers(A.regular(H.D,12),b)
 boundary={k:rings(X[k]) for k in X}
 for k,cycles in boundary.items():
  assert len(cycles)==(2 if k=='C' else 1)
  assert all(len(comp)==1 and H.twice(comp[0])>0 for comp in cycles)
 c0,c1=[i[0] for i in boundary['C']]
 best=min(vertex_distance(p,a,b) for x,y in [(c0,c1),(c1,c0)] for p in x for a,b in A.edges(y))
 d2,p0,p1=best
 assert 149**2*H.ONE<1000**2*d2<150**2*H.ONE
 print('H assigned %.12f; 5-label Jordan components 1/2/1/1/1, no holes; distance %.12f'%(float(R.twice(v)/R.twice(s['H'])),float(d2)**.5))
 for sr,dr in [(0,0),(1,0),(0,1),(1,1)]:
  ss=[s[k] for k in 'BCFIJ']+[s['H'] if sr else v]
  tt=[t[k] for k in 'BCFIJ']+[t['H'] if dr else R.poly(g['H'],v)]
  nodes=[]
  for i,u in enumerate(ss):
   for j,w in enumerate(tt):
    z=H.inter(H.poly(u),H.poly(R.poly(iv['C'],w)))
    if z:nodes.append(('BCFIJH'[i]+'BCFIJH'[j],z))
  adj={i:set() for i in range(len(nodes))};mid={}
  for i,(_,a) in enumerate(nodes):
   for j,(_,b) in enumerate(nodes[:i]):
    z=next((w0 for x,y in A.edges(a) for r,s0 in A.edges(b) if (w0:=shared(x,y,r,s0)) is not None),None)
    if z:adj[i].add(j);adj[j].add(i);mid[i,j]=mid[j,i]=z
  ends=[{i for i,(_,z) in enumerate(nodes) if H.inter(H.poly(c),z)} for c in (c0,c1)]
  frontier=deque((i,[i])for i in ends[0]);seen=set(ends[0]);path=None
  while frontier:
   i,path0=frontier.popleft()
   if i in ends[1]:path=path0;break
   for j in adj[i]-seen:seen.add(j);frontier.append((j,path0+[j]))
  print('additional H allowed on source,target',sr,dr,'positive cells',len(nodes),'route',None if path is None else [nodes[i][0] for i in path],flush=True)
  if sr==dr:
   assert len(nodes)==(12 if sr else 11) and bool(path)==bool(sr)
  if path:
   print('shared edge midpoints',[tuple(float(x) for x in mid[i,j]) for i,j in zip(path,path[1:])])
if __name__=='__main__':main()
