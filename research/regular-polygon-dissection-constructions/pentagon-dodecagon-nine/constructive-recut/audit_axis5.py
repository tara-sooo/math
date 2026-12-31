"""Independent audit of the five mirror-exchanged pairs. This validates five
closed Jordan polygons, not a nine-piece upper bound, nor impossibility of an
asymmetrical four-piece finish. Usage: python3 audit_axis5.py BASE FILE.json
"""
from pathlib import Path
import sys,json
args=sys.argv[:];sys.path.insert(0,str(Path(__file__).resolve().parent))
import audit_all9_transfers as V
A,U,H=V.A,V.U,V.H
def rot_equal(a,b):
 if len(a)!=len(b)or a[0]not in b:return False
 i=b.index(a[0]);return a==b[i:]+b[:i]
def mirror(p):return A.simple_ccw(tuple((-x,y)for x,y in p))
def run(file):
 d=json.loads(Path(file).read_text());par=[A.regular(V.row(p),n)for p,n in zip(d['parents'],(5,12))]
 res=[A.simple_ccw(V.row(p))for p in d['residual_halves']];ps=[tuple(A.simple_ccw(V.row(p))for p in q)for q in d['pieces']]
 assert len(ps)==len(d['motions'])==5
 for i,(f,x,y,t)in enumerate(d['motions']):
  m=H.Motion(V.pt(t),(V.dec(x),V.dec(y)),f);assert f in(-1,1)and A.dot(m.u,m.u)==H.ONE
  r=A.simple_ccw(tuple(U.rdata(m)(p)for p in ps[i][0]));assert rot_equal(r,ps[i][1])
 for side,perm in enumerate(((0,1,2,4,3),(0,2,1,3,4))):
  pp=[p[side]for p in ps];pr=par[side];g=res[side];assert all(x.sign()>=0 for x,y in g)
  assert all(rot_equal(mirror(pp[i]),pp[j])for i,j in enumerate(perm))
  ts=[];polys=pp+[g,mirror(g)]
  for r in polys:
   assert all(A.orient(a,b,v)>=0 for a,b in A.edges(pr)for v in r)
   ear=V.earclip(r);assert U.area(ear)==U.area([r]);assert all(V.sep(t,u)for t in ear for u in ts);ts+=ear
  A.covers(pr,polys);assert U.area(polys)==U.area([pr])==3*H.ONE and 2*U.area([g])==V.dec(d['twice_residual_half'])
  contact=[(a[1],b[1])for a,b in A.edges(g)if not a[0] and not b[0] and a[1]!=b[1]]
  print('chart',side,'five occupied',float(U.area(pp)),'one remaining half',len(g),float(U.area([g])),'positive axial contact intervals',[(float(a),float(b))for a,b in contact],flush=True)
 print('strict independent 5-pair, both closed partitions with supplied unfilled halves; mirror permutations distinct.',flush=True)
if __name__=='__main__':run(args[2])
