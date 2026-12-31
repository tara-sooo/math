"""Verify a simultaneous triangle relay relative to the preceding static
packing without using the discovery trace, line reconstruction, or floating
coordinates. Inputs include both exact packings. Actual boundary ledger,
source/target carriers and disjointness are reported separately.
"""
from pathlib import Path
import sys,json
from collections import Counter,defaultdict
argv=sys.argv[:];sys.path.insert(0,str(Path(__file__).resolve().parent))
import audit_all9_transfers as V
H,A,U=V.H,V.A,V.U
def read(filename):
 z=json.loads(Path(filename).read_text());s={k:A.simple_ccw(V.row(p))for k,p in z['source'].items()};g={}
 for k,(a,u,sg) in z['motions'].items():g[k]=H.Motion(V.pt(a),V.pt(u),sg)
 if len(s)==5:
  ss,tt,m0,_=U.R.R.setup('7101','0030000000')
  for k in 'ADEG':s[k]=A.simple_ccw(ss[k]);g[k]=H.Motion(*m0[k])
 assert len(s)==len(g)==9
 return z,s,g
def net(rr):
 vertices=list(dict.fromkeys(p for _,r in rr for p in r));N=Counter()
 for coef,r in rr:
  for a,b in A.edges(r):
   d=A.diff(b,a);xs=sorted((A.dot(A.diff(v,a),d),i)for i,v in enumerate(vertices)if A.on(a,b,v))
   for (_,x),(_,y) in zip(xs,xs[1:]):N[min(x,y),max(x,y)]+=coef if x<y else -coef
 return not any(N.values())
def overlap(tri,tt):
 o=H.ZERO
 for t in tt:
  if V.sep(t,tri):continue
  x=H.inter(t,tri);assert x;o+=H.twice(x)/2
 return o
def run(pr,ne):
 first,s,G=read(pr);z,new,G1=read(ne);assert G==G1
 word=z['word'];data=z.get('transferTriangle')
 if data is None:
  prev=first.get('seamHistory',[]);hist=z['seamHistory'];assert len(hist)==len(prev)+1 and hist[:-1]==prev and hist[-1]['word']==word
  data=hist[-1]['crease']
 tri=A.simple_ccw(V.row(data));assert len(tri)==3;vol=U.area([tri]);Id=H.Motion();m=Id
 moves=defaultdict(list);ss=[];tt=[]
 for n,k in enumerate(word):
  v=(G[k].inv()if n%2 else G[k]).compose(m)
  if n%2:
   x=v.image(tri);assert set(G[k].image(x))==set(m.image(tri));moves[k].append((-1,x))
  else:
   a,b=m.image(tri),v.image(tri);assert set(G[k].image(a))==set(b)
   moves[k].append((1,a));ss.append(a);tt.append(b)
  m=v
 assert len(word)%2 and V.dec(first['remaining'])-V.dec(z['remaining'])==vol
 for k in new:
  assert net([(1,s[k]),*moves[k],(-1,new[k])]),k
         # boundary winding proves the signed polygon identity for this label.
 print('all nine signed ledgers',len(word),'alternating operations',len(ss),'forward patches, net gain',float(vol),flush=True)
 src={k:V.earclip(r)for k,r in s.items()};dst={k:[G[k].image(q)for q in ts]for k,ts in src.items()}
 disjoint=all(V.sep(a,b)for xx in (ss,tt)for i,a in enumerate(xx)for b in xx[:i])
 src_share=[];dst_share=[]
 for i,k in enumerate(word[::2]):
  av=sum((overlap(ss[i],q)for q in src.values()),H.ZERO) if i==0 else overlap(ss[i],src[word[2*i-1]])
  bv=sum((overlap(tt[i],q)for q in dst.values()),H.ZERO) if 2*i+1==len(word)else overlap(tt[i],dst[word[2*i+1]])
  src_share.append(av== (H.ZERO if i==0 else vol));dst_share.append(bv== (H.ZERO if 2*i+1==len(word)else vol))
 assert all(src_share) and all(dst_share) and disjoint
 print('proper old carriers S/T',src_share,dst_share,'disjoint forward patches on both charts',disjoint,flush=True)
if __name__=='__main__':run(argv[2],argv[3])
