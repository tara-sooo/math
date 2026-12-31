"""Certify simultaneous disjoint cyclic exchanges. Not a complete dissection.
Run: python pack_return_exact.py <base> <tag> <selector> <word:period>...
Each word starts in old H, alternates new motion and old target cell,
and finishes in H. Visits to H in the middle are permitted."""
from return_exact import *
def replay(base,tag,selector,items):
 data=setup(tag,selector);s,t,g,g0=data
 allx=[];ally=[];Hx=[];Hy=[];descr=[]
 for w,d in items:
  p,q,xs,ys=make(data,w,d)
  for a in xs:
   assert all(not twice(clip(a,k)) for k in allx)
  for b in ys:
   assert all(not twice(clip(b,k)) for k in ally)
  allx.extend(xs);ally.extend(ys)
  xH=[a for old,a in zip('H'+w[1:-1:2],xs) if old=='H']
  yH=[b for old,b in zip(w[1::2],ys) if old=='H']
  assert sorted([frozenset(poly(g['H'],a)) for a in xH],key=lambda k:sorted(k))==sorted([frozenset(k) for k in yH],key=lambda k:sorted(k)),(w,d)
  Hx.extend(xH);Hy.extend(yH)
  descr.append([w,d,len(p),len(xH),float(sum((twice(k)/2 for k in xH),ZERO))])
 area=sum((twice(k)/2 for k in Hx),ZERO)
 print('EXACT_NONRECORD',tag,selector,'H_patches',len(Hx),'source_patches',len(allx),'target_patches',len(ally),'H_area',float(twice(s['H'])/2),'filled',float(area),'share',float(2*area/twice(s['H'])),'words',descr,flush=True)
 return data,allx,ally,Hx,Hy
if __name__=='__main__':
 _,base,tag,selector,*pairs=sys.argv
 replay(base,tag,selector,[(i.split(':')[0],int(i.split(':')[1])) for i in pairs])
