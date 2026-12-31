"""Independent replay of the separate 4-piece grid construction. Import only
the submitted exact coordinates and rigid maps (including residual loops).
Check positive ear triangulations, convex-parent inclusion, all pairwise SAT
separations, and the closed boundary of each parent as a subdivided 1-chain.
Enumerate only exact area assignments forced by five potential new pieces.
"""
from pathlib import Path
import sys,json,subprocess,itertools
args=sys.argv[:];sys.path.insert(0,str(Path(__file__).resolve().parent))
import audit_all9_transfers as V
A,U,H=V.A,V.U,V.H
def run(mod):
 z=subprocess.run([sys.executable,'-B',str(mod),'--field',str(Path(args[1])/'recut/field.py'),'--print-material'],check=True,capture_output=True,text=True)
 r=json.loads(z.stdout.splitlines()[-1]);dec=V.dec;un=lambda rr:[U.clean(A.simple_ccw(V.row(g)))for g in rr]
 D,P=un(r['parents']);D=A.regular(D,12);P=A.regular(P,5);ss,tt,sa,tb=map(un,(r['kept_source'],r['kept_target'],r['residual_source'],r['residual_target']))
 assert len(ss)==len(tt)==4 and len(sa)==2 and len(tb)==4 and U.area([D])==U.area([P])==3*H.ONE
 for a,b,(mirror,v)in zip(ss,tt,r['motions']):
  assert type(mirror)is bool;v=V.pt(v);m=H.Motion(v,(H.ONE,H.ZERO),-1 if mirror else 1)
  x=A.simple_ccw(tuple(U.rdata(m)(p)for p in a));j=b.index(x[0]);assert x==b[j:]+b[:j]
 for parent,keep,res in ((D,ss,sa),(P,tt,tb)):
  tris=[]
  for poly in keep+res:
   for a,b in A.edges(parent):assert all(A.orient(a,b,v)>=0 for v in poly)
   ear=V.earclip(poly);assert U.area(ear)==U.area([poly]);assert all(V.sep(v,w)for v in ear for w in tris);tris+=ear
  for i,r1 in enumerate(res):
   for r2 in res[:i]:assert all(not A.overlap(a,b,c,d)for a,b in A.edges(r1)for c,d in A.edges(r2))
  A.covers(parent,keep+res)
 used=U.area(ss);assert U.area(tt)==used and U.area(sa)==U.area(tb)==3*H.ONE-used
 aa=[U.area([v])for v in sa];ba=[U.area([v])for v in tb]
 print('strict grid4 verified, used',float(used),'free',float(U.area(sa)),'S gaps',[(len(g),float(x))for g,x in zip(sa,aa)],'T gaps',[(len(g),float(x))for g,x in zip(tb,ba)],flush=True)
 subset=[k for k in range(16)if sum((ba[i]for i in range(4)if k>>i&1),H.ZERO)==aa[0]]
 hit=[]
 for j in range(4):
  idx=[h for h in range(4)if h!=j]
  for X in itertools.product((0,1),repeat=3):
   s=sum((ba[i]for i,k in zip(idx,X)if k),H.ZERO);u=aa[0]-s;v=ba[j]-u
   if u>H.ZERO and v>H.ZERO:hit.append((j,tuple(i for i,k in zip(idx,X)if k),float(u),float(v)))
 print('same source possible?(exact subset sums)',subset,'different-source assignments',len(hit),hit,flush=True)
 def diameter2(poly):
  return max(A.dot(d,d)for i,x in enumerate(poly)for y in poly[:i]for d in [A.diff(x,y)])
 aa2=[diameter2(p)for p in sa];bb2=[diameter2(p)for p in tb]
 z,u,v=bb2[0],aa2[0],aa2[1]
 assert not subset and len(hit)==8 and {j for j,*_ in hit}=={0,1}
 assert z>v and z>u and bb2[1]>u
 assert 10000*z>146**2*H.ONE and 10**6*u<435**2*H.ONE and 10**6*v<1022**2*H.ONE
 assert 435+1022<1460
 d=z-u-v;assert d>H.ZERO and d*d>4*u*v
 # The connected 11-gon, being too long for either source component, must
 # take two of five pieces. Each other target component is one whole piece.
 # No exact area subset exists, so the two 11-gon pieces come from different
 # source components. The two closed sets meet; hence diameter <= d0+d1,
 # contradicted by the preceding exact inequality. Not a new overall bound.
 print('strict diameter gap for fixed four: 11-gon diameter exceeds the SUM of source diameters; five-piece completion of these gaps impossible.',flush=True)
 return hit
if __name__=='__main__':run(Path(args[2]))
