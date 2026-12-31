from pathlib import Path
import sys,importlib.util
import argparse
ap=argparse.ArgumentParser(description='Independently check CCW winding and connected components on the exact 7101/003 partial patches.')
ap.add_argument('partial',nargs='?',type=Path,help='path to check_positive_patches.py; defaults to a neighboring copy')
cfg=ap.parse_args()
import audit_positive_geometry as ag
if cfg.partial: partial=cfg.partial
else:
 here=Path(__file__).resolve().parent
 partial=next((p for d in (here,here.parent) for p in [d/'check_positive_patches.py'] if p.is_file()),None)
 if partial is None:ap.error('supply the path to check_positive_patches.py')
S=importlib.util.spec_from_file_location('positive_patch',partial)
pp=importlib.util.module_from_spec(S);sys.modules[S.name]=pp;S.loader.exec_module(pp)
def comps(polys):
 pts=list(dict.fromkeys(p for q in polys for p in q));before={}
 for i,q in enumerate(polys):
  for a,b in ag.edges(ag.simple_ccw(q)):
   d=ag.diff(b,a);ids=sorted((ag.dot(ag.diff(p,a),d),j) for j,p in enumerate(pts) if ag.on(a,b,p))
   for (_,k),(_,l) in zip(ids,ids[1:]):
    before.setdefault((min(k,l),max(k,l)),[]).append(i)
 G={i:{i} for i in range(len(polys))}
 for links in before.values():
  for i in links:G[i].update(links)
 rem=set(G);k=0
 while rem:
  seen=set([next(iter(rem))])
  for _ in range(len(G)):seen.update(set.union(*(G[i] for i in seen)))
  rem-=seen;k+=1
 return k
snap=[]
def inspect_disjoint(arr):
 # Read the generator's exact vertices before its own clipping-based checks; use
 # them only as proposed polygons. Our validation below uses different code.
 fr=sys._getframe(1)
 if fr.f_code.co_name=='faces' and len(fr.f_locals['parent'])==5:
  L=fr.f_back.f_locals
  snap.append((dict((k,list(v)) for k,v in L['X'].items()),L['S'],L['T'],L['G'],list(L['rs']),list(L['rt'])))
 return original(arr)
original=pp.disjoint;pp.disjoint=inspect_disjoint
try:pp.main()
finally:pp.disjoint=original
assert len(snap)==3
print('independent checks on',len(snap),'stages',flush=True)
for n,(X,S,T,G,rs,rt) in enumerate(snap):
 src=[p for v in X.values() for p in v]+[S[i] for i in 'ADEG']+rs
 dst=[]
 for i,v in X.items():
  r=(G[i].u[0],-G[i].f*G[i].u[1]);s=(G[i].u[1],G[i].f*G[i].u[0]);t=G[i].v
  assert ag.sn(ag.dot(r,r)-1)==ag.sn(ag.dot(s,s)-1)==ag.sn(ag.dot(s,r))==0
  for p in v:dst.append([(ag.dot(r,pt)+t[0],ag.dot(s,pt)+t[1]) for pt in p])
 dst.extend(T[i] for i in 'ADEG');dst.extend(rt)
 # Separate method: exact oriented-edge cancellation/winding, not convex intersection tests.
 ag.covers(ag.regular(pp.pent,5),src);ag.covers(ag.regular(pp.D,12),dst)
 assert ag.sn(sum(ag.algebraic_area2(ag.simple_ccw(q)) for q in rs)-sum(ag.algebraic_area2(ag.simple_ccw(q)) for q in rt))==0
 print(n,len(src),len(dst),'comps',[(k,comps(X[k])) for k in X], 'residual component counts',comps(rs),comps(rt),'remaining',sum(float(ag.algebraic_area2(q))*.5 for q in rs),flush=True)

assert [comps(snap[-1][0][k]) for k in 'BCFIJ']==[4,1,1,1,2]
assert [comps(snap[-1][i]) for i in (-2,-1)]==[2,3]
