"""Exact two-parent partial construction covering ALL of the omitted H, not just the corners.
Regular disks, no overlap of the nine areas, strict full H coverage in each parent.
Usage: python3 whole_h39_exact.py BASE CERT [--svg FILE]. Not a nine-piece dissection."""
from core_skeleton_exact import *
def run(fn):
 d=json.load(open(fn));s,t,g,r=case39();K='BCFIJ';A='BCFIJH';fix='ADEG';den=d['D'];P={};TR={};Y={};natives={}
 def Q(u):return ONE*Fraction(str(u)).numerator/Fraction(str(u)).denominator
 def scale(p,m,n):return tuple(add(m,vec(sub(q,m),ONE/n))for q in p)
 def cutarea(p,tri):return sum((twice(clip(ccw(p),tt))for tt in tri if not apart(ccw(p),tt)),ZERO)
 for k in K:
  stock={}
  def reg(tok,p):
   for j,z in enumerate(p):stock[(*tok,j)]=z
  core=s[k];c=centroid(core);reg(('N',k),scale(core,c,25))
  for i in A:reg(('BS',i),s[i]);reg(('BT',i),tuple(ev(r[k],q)for q in t[i]))
  for j,x in enumerate(s['H']):
   u,v=s['H'][j-1],s['H'][(j+1)%4];p=(x,add(x,vec(sub(u,x),ONE/1000)),add(x,vec(sub(v,x),ONE/1000)))
   if d['source_corner_labels'][j]==k:reg(('S',j),p)
   if d['target_corner_labels'][j]==k:reg(('T',j),tuple(ev(r[k],ev(g['H'],q))for q in p))
  mat={};ep=ONE/50000000
  for token,x,y in d['anchors'][k]:
   tok=tuple(token);u=Q(x);v=Q(y);z=[ww for kk,ww in stock.items()if kk[:-1]==tok[:-1] and u-ep<ww[0]<u+ep and v-ep<ww[1]<v+ep];assert len(z)==1,(k,tok);mat[tok]=z[0]
  def point(token):
   if token[0]=='R':return token[1]*ONE/den,token[2]*ONE/den
   if token[0]=='L':
    a=mat[tuple(token[1])];b=mat[tuple(token[2])];return add(a,vec(sub(b,a),ONE*token[3]/den))
   return mat[tuple(token)]
  v=tuple(point(z)for z in d['rings'][k]);jordan(v);tri=tritest(v,d['tris'][k]);aa=[poly(g[k],q)for q in tri];assert all(set(poly(r[k],q))==set(p)for q,p in zip(aa,tri))
  assert contained(v,ccw(pent)) and contained(poly(g[k],v),ccw(D)),('outside',k)
  assert all(apart(p,s[j])and apart(q,t[j])for p,q in zip(tri,aa)for j in fix),('fixed overlap',k)
  P[k]=v;TR[k]=tri;Y[k]=aa;k0=scale(s[k],centroid(s[k]),50);natives[k]=cutarea(k0,tri)==twice(ccw(k0));assert cutarea(s[k],tri)>0,('no positive native area',k)
  print('EXACT moving disk',k,'vertices',len(v),'area',float(twice(v)/2),'contains positive old '+k,'canonical 1/50 core',natives[k],flush=True)
 for i,j in combinations(K,2):
  assert all(apart(x,y)for x in TR[i]for y in TR[j]),('source overlap',i,j)
  assert all(apart(x,y)for x in Y[i]for y in Y[j]),('target overlap',i,j)
 for side,(H,X)in enumerate(((s['H'],TR),(t['H'],Y))):
  occ={k:cutarea(H,X[k])for k in K};assert sum(occ.values(),ZERO)==twice(ccw(H)),('unfilled old H',side,{k:float(v)for k,v in occ.items()},float(twice(ccw(H))))
  print('EXACT entire closed H covered',('source','target')[side],{k:float(a/2)for k,a in occ.items()if a>0},flush=True)
 total=sum((twice(s[k])/2 for k in A),ZERO);area=sum((twice(P[k])/2 for k in K),ZERO);assert 0<area<total
 print('EXACT PARTIAL residual coverage fraction',float(area/total),'area',float(area),'target and source vacancies',float(total-area),'full-H AND 5 Jordan but NOT full parents',flush=True)
 return s,t,g,P,area,total
if __name__=='__main__':
 s,t,g,P,a,u=run(sys.argv[2])
 if len(sys.argv)>4 and sys.argv[3]=='--svg':
  from render_bodies import render
  f=Path(sys.argv[4]);render(s,t,g,P,a,u,f)
  txt=f.read_text().replace('Five Jordan pieces reach all four corners','Five Jordan pieces cover all of H').replace('Five Jordan polygons connecting all old H corners to the native piece bodies','Five Jordan polygons covering the whole omitted H in both assemblies').replace('All eight corner wedges have positive width; some verified connectors are too narrow to see at this scale.','The entire old H is covered on both sides. Yellow gaps elsewhere prevent a full dissection.')
  f.write_text(txt)
