"""Exact planar arrangement for the rational nominal layouts.
It also supplies an ordering of face and edge references for the validated
algebraic parent realization, once a parent witness in the certified boxes is supplied."""
from candidate_cert import *
from functools import cmp_to_key
def edgeset(es):return {tuple(sorted((a,b))) for a,b in es if a!=b}
def split_all(es,more):
 E=set(); pts=set(itertools.chain.from_iterable(es))|set(more)
 for a,b in es:
  d=sub(b,a); vs=[p for p in pts if cross(a,b,p)==0 and all(min(a[i],b[i])<=p[i]<=max(a[i],b[i]) for i in (0,1))]
  vs.sort(key=lambda p:sum((p[i]-a[i])*d[i] for i in (0,1)))
  E.update(edgeset(zip(vs,vs[1:])))
 return E
def area2(ps):return sum(det(a,b) for a,b in zip(ps,ps[1:]+ps[:1]))
def canonical(p):
 i=p.index(min(p));return p[i:]+p[:i]
def sortedaround(v,nbr):
 def half(z):return 0 if z[1]>0 or z[1]==0 and z[0]>0 else 1
 def cmp(a,b):
  x,y=sub(a,v),sub(b,v);u,vv=half(x),half(y)
  if u!=vv:return u-vv
  d=det(x,y)
  if d==0:raise ValueError('overlaid rays: split graph first')
  return -1 if d>0 else 1
 return sorted(nbr,key=cmp_to_key(cmp))
def faces(es):
 N=defaultdict(set)
 for a,b in es:N[a].add(b);N[b].add(a)
 N={v:sortedaround(v,ns) for v,ns in N.items()}
 available=set((p,q) for p in N for q in N[p]); cc=[]
 while available:
  a,b=key=min(available);p=[]
  while True:
   assert (a,b) in available;available.remove((a,b));p.append(a)
   nr=N[b];n=nr[(nr.index(a)-1)%len(nr)];a,b=b,n
   if (a,b)==key:break
  assert len(set(p))==len(p),'non-Jordan boundary'
  cc.append((area2(p),tuple(canonical(p))))
 assert sum(z<0 for z,_ in cc)==1 and sum(z for z,_ in cc)==0
 return list(sorted(p for z,p in cc if z>0))
def within(q,ps):
 x,y=q;m=0
 for a,b in zip(ps,ps[1:]+ps[:1]):
  if (a[1]>y)!=(b[1]>y):
   at=a[0]+F(y-a[1],b[1]-a[1])*(b[0]-a[0])
   if at>x:m+=1
 return m%2==1
def ipoint(ps):
 levels=sorted({p[1] for p in ps}); y=(levels[0]+levels[1])*F(1,2)
 xs=sorted(a[0]+F(y-a[1],b[1]-a[1])*(b[0]-a[0]) for a,b in zip(ps,ps[1:]+ps[:1]) if (a[1]>y)!=(b[1]>y))
 return ((xs[0]+xs[1])*F(1,2),y)
def run():
 A,B=read()
 X=[meet(e,f) for e in A if not isbd(e) for f in B if not isbd(f) if classify(e,f,0)=='transverse']
 FA,FB,I=faces(edgeset(A)),faces(edgeset(B)),faces(split_all(A+B,X))
 Q=(21260**2); result=[]
 for k,p in enumerate(I,1):
  q=ipoint(p);a,=[i+1 for i,u in enumerate(FA) if within(q,u)];b,=[i+1 for i,v in enumerate(FB) if within(q,v)]
  result.append((k,a,b,p,F(area2(p),2*Q)))
 assert len(result)==57
 for cnt,j,ff in [(13,1,FA),(23,2,FB)]:
  assert len(ff)==cnt
  for n,P in enumerate(ff,1):assert sum(cell[4] for cell in result if cell[j]==n)==F(area2(P),2*Q)
 assert sum(cell[4] for cell in result)==1
 T=Counter((r[1],r[2]) for r in result)
 summary={'parentFaces':[len(FA),len(FB)],'meshVertices':[len({p for e in A for p in e}),len({p for e in B for p in e})],'meshEdges':[len(A),len(B)],'interiorCrossings':len(X),'faces':len(result),'connectedParentPairIntersections':len(T),'parentPairIntersectionsWithMultipleComponents':{f'{a},{b}':c for (a,b),c in T.items() if c!=1},'minimumAreaAsFraction':str(min(z[4] for z in result))}
 return FA,FB,result,summary
if __name__=='__main__':
 A,B,R,Q=run(); print(json.dumps(Q,ensure_ascii=False,indent=2))
 if '--export' in sys.argv:
  path=pathlib.Path(__file__).parent
  E={'warning':'Rational nominal SVG reconstruction, NOT exact source-congruence certificate.','summary':Q,'cells':[{'id':k,'ALabel':a,'BLabel':b,'nominalVertices':[[str(p[0]),str(p[1])] for p in ps],'nominalAreaFraction':str(ar)} for k,a,b,ps,ar in R]}
  (path/'nominal-overlay.json').write_text(json.dumps(E,separators=(',',':'))+'\n')
  def f(p):return tuple(1000*(float(t)-l)/21260+7 for t,l in zip(p,[1707,5553]))
  svg=['<svg xmlns="http://www.w3.org/2000/svg" width="700" height="732" viewBox="0 0 1014 1060">','<title>Candidate overlay: 57 cells of square intermediary (schematic)</title>','<rect fill="white" width="1014" height="1060"/>']
  for k,a,b,ps,ar in R:
   val=' '.join('%.6f,%.6f'%f(p) for p in ps);svg.append(f'<polygon fill="hsl({(a*17+b*33)%360},60%,84%)" points="{val}"/>')
  for par,col,w in [(A,'#2a4c78',2.2),(B,'#bd511a',1.4)]:
   for p in par:svg.append('<polygon fill="none" stroke="%s" stroke-width="%.1f" stroke-linejoin="round" points="%s"/>'%(col,w,' '.join('%.6f,%.6f'%f(q) for q in p)))
  svg+=['<text x="8" y="1040" font-size="19" font-family="sans-serif">Blue: 30-gon layout. Orange: 60-gon layout. Nominal overlay, not a congruence proof.</text>','</svg>'];(path/'candidate-overlay.svg').write_text('\n'.join(svg)+'\n')
