"""Independent group-free audit of whole H in one source B and in target B.
Coordinates from finite line/rational selectors only; actual containment uses
convex-interior exclusion plus winding, NOT area obtained by clipping old H.
The old F has positive overlap but need not retain its canonical 1/50 core.
"""
import sys,json
from pathlib import Path
from decimal import Decimal
argv=sys.argv[:];sys.path.insert(0,str(Path(__file__).resolve().parent))
import audit_skeleton39 as Z
H,A,U,U0=Z.H,Z.A,Z.U,Z.U0
def run(file):
 d=json.loads(Path(file).read_text(),parse_float=Decimal);D=d['D'];ks='BCFIJ';alpha='ABCDEFGHIJ';src,dst=U0.variants(U0.cells(7,39*H.ONE/50),0,1)
 s=dict(zip(alpha,src));t=dict(zip(alpha,dst));G={k:H.Motion(*list(U0.matches(p,t[k]))[int(j)]) for (k,p),j in zip(s.items(),'0140000000')}
 assert d['source_corner_labels']==d['target_corner_labels']=='BBBB'
 S={};T={};ss={};tt={};bad=[];small=H.ONE/50000000
 for k in ks:
  stock={}
  def put(tok,v):stock[tuple(tok)]=tuple(v)
  core=s[k];c=Z.center(core);put(('N',k),Z.scale(core,c,H.ONE/25))
  for old in ks+'H':
   put(('BS',old),s[old]);put(('BT',old),tuple(G[k].inv().apply(x)for x in t[old]))
  if k=='B':
   h=s['H']
   for j,x in enumerate(h):
    w=Z.scale((x,h[j-1],h[(j+1)%4]),x,H.ONE/1000)
    put(('S',j),w);put(('T',j),tuple(G[k].inv().apply(G['H'].apply(v))for v in w))
  table={}
  for tok,x,y in d['anchors'][k]:
   u=Z.rat(x),Z.rat(y);v=[p for p in stock[tuple(tok[:-1])]if all(-small<p[j]-u[j]<small for j in (0,1))]
   assert len(v)==1;table[tuple(tok)]=v[0]
  def cv(token):
   if token[0]=='R':return token[1]*H.ONE/D,token[2]*H.ONE/D
   if token[0]=='L':
    a,b=table[tuple(token[1])],table[tuple(token[2])];return Z.scale((b,),a,token[3]*H.ONE/D)[0]
   return table[tuple(token)]
  r=tuple(cv(u)for u in d['rings'][k]);assert A.simple_ccw(r)==r
  m=U.rdata(G[k]);S[k]=r;T[k]=A.simple_ccw(tuple(m(x)for x in r))
  ss[k]=Z.tris(r,d['tris'][k]);tt[k]=[A.simple_ccw(tuple(m(x)for x in tri))for tri in ss[k]]
  assert any(not Z.strict_apart(tri,A.simple_ccw(core))for tri in ss[k])
  can=A.simple_ccw(Z.scale(core,c,H.ONE/50))
  if k!='F':Z.anchor(r,can)
  else:
   for u in can:
    for den in (2,5,17,101):
     x=Z.scale((u,),c,H.ONE*(den-1)/den)[0]
     if any(A.on(a,b,x)for a,b in A.edges(r)):continue
     if Z.winding(r,x)==0:bad.append(x)
   assert bad,'expected a strict missing point of the F core'
 for k in 'ADEG':
  S[k]=A.simple_ccw(s[k]);T[k]=A.simple_ccw(t[k]);ss[k]=[S[k]];tt[k]=[T[k]]
  assert set(A.simple_ccw(tuple(G[k].apply(x)for x in S[k])))==set(T[k])
 for par,x,tr in ((A.regular(H.pent,5),S,ss),(A.regular(H.D,12),T,tt)):
  seen=[]
  for k,r in x.items():
   assert not any(A.orient(a,b,v)<0 for a,b in A.edges(par)for v in r) and not any(not Z.strict_apart(p,q)for p in tr[k]for q in seen)
   seen+=tr[k]
 Z.anchor(S['B'],s['H']);Z.anchor(T['B'],t['H'])
 extra=tuple(G['B'].inv().apply(x)for x in t['H']);assert Z.separate_boxes(tuple(s['H']),extra)
 ar=U.area([S[k]for k in ks]);tot=U.area([s[k]for k in ks+'H']);gap=tot-ar;assert gap==3*H.ONE-U.area(list(T.values())) and gap>H.ZERO
 print('strict B contains both entire old H regions in the two charts, with DISJOINT preimages in the source; H area',float(U.area([s['H']])),flush=True)
 print('5 disks sides',[len(S[k])for k in ks],'; 5 positive native overlaps; complete 1/50 cores B,C,I,J but not F. area',float(ar), 'fraction',float(ar/tot),'true parent gap',float(gap),flush=True)
if __name__=='__main__':run(argv[2])
