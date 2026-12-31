"""Exact boundary overlay for a new C rigid motion in 7201/E with eight pieces
fixed. All incidence, winding, and coverage tests are exact in the common field.
Run: python3 new_C_7201_proof.py <base> [--svg path] [--json path]. Positive gaps remain.
"""
import sys
from pathlib import Path
from collections import Counter
sys.path.insert(0,str(Path(__file__).resolve().parent))
saved=sys.argv[:]
import audit_nine_gap as U
A,H,N=U.A,U.H,U.N
from functools import lru_cache
def between(a,b,x):return not (x<min(a,b) or max(a,b)<x)
old_on=A.on
def boxed_on(a,b,x):
 if not between(a[0],b[0],x[0]) or not between(a[1],b[1],x[1]):return False
 return A.orient(a,b,x)==0
old_ov=A.overlap
def boxed_ov(a,b,c,d):
 if any(max(a[i],b[i])<min(c[i],d[i]) or max(c[i],d[i])<min(a[i],b[i]) for i in (0,1)):return False
 return old_ov(a,b,c,d)
A.on=boxed_on;A.overlap=boxed_ov;A.orient=lru_cache(32000)(A.orient)
def loops(es):
 g=dict(es);assert len(g)==len(es)==len(set(g.values())) and set(g)==set(g.values())
 rr=[]
 while g:
  h=k=next(iter(g));p=[]
  while k in g:p.append(k);k=g.pop(k)
  assert k==h;A.simple_ccw(p);rr.append(tuple(p))
 return rr
def at(a,e,t):return tuple(x+t*y for x,y in zip(a,e))
def inner(p,z):
 w=0
 for a,b in A.edges(p):
  assert not A.on(a,b,z)
  d=A.orient(a,b,z)
  if (z[1]-a[1]).sign()>=0 and (b[1]-z[1]).sign()>0 and d>0:w+=1
  if (z[1]-b[1]).sign()>=0 and (a[1]-z[1]).sign()>0 and d<0:w-=1
 assert w in (0,1);return bool(w)
def split(p,q):
 pp=list(A.edges(p));qq=list(A.edges(q));sp=[{H.ZERO:a,H.ONE:b}for a,b in pp];sq=[{H.ZERO:a,H.ONE:b}for a,b in qq]
 for i,(a,b) in enumerate(pp):
  e=A.diff(b,a)
  for j,(u,v) in enumerate(qq):
   f=A.diff(v,u);d=A.cross(e,f);g=A.diff(u,a)
   if not d:
    assert A.cross(g,e);continue # no coincident carrier
   sx=A.cross(g,f);tx=A.cross(g,e)
   if d<H.ZERO:sx=-sx;tx=-tx;d=-d
   if sx<H.ZERO or tx<H.ZERO or d<sx or d<tx:continue
   s=sx/d;t=tx/d
   assert H.ZERO<s<H.ONE and H.ZERO<t<H.ONE # transverse, not endpoints
   z=at(a,e,s);assert z==at(u,f,t);sp[i][s]=sq[j][t]=z
 def segs(bs):
  return [(x,y)for dic in bs for verts in [[dic[t]for t in sorted(dic)]]for x,y in zip(verts,verts[1:])]
 return segs(sp),segs(sq)
def mid(e):return tuple((a+b)/2 for a,b in zip(*e))
def residual(bd,chosen):
 allset=set(bd);assert len(allset)==len(bd)
 for a,b in A.edges(chosen):
  if (a,b) in allset:allset.remove((a,b))
  else:assert (b,a)not in allset;allset.add((b,a))
 return loops(allset)
def main():
 S,T,G,X,rs,rt=N.initial()
 for w in [(0,'C','free',(None,None)),(1,'C','any',(5798255,-4896794)),(0,'C','free',(21521409,538003))]:X,rs,rt=N.apply(G,X,rs,rt,*w)
 pa=U.rings(X['C']+rs);qb=U.rings([G['C'].image(p)for p in X['C']]+rt)
 assert len(pa)==len(qb)==len(pa[0])==len(qb[0])==1
 p=A.simple_ccw(pa[0][0]);q=A.simple_ccw(qb[0][0])
 assert len(p)==9 and len(q)==8 and U.area([p])==U.area([q])
 z=161*H.ONE/113;iso=H.Motion((473*H.ONE/247,-113*H.ONE/331),((1-z*z)/(1+z*z),2*z/(1+z*z)),1)
 f=U.rdata(iso);g=U.rdata(iso.inv());mq=tuple(f(v)for v in q)
 print("exact old/new parent domains established",len(p),len(q),flush=True)
 lp,lq=split(p,mq);print("transverse crossings",len(lp)-len(p),flush=True);rr=loops([s for s in lp if inner(mq,mid(s))]+[s for s in lq if inner(p,mid(s))])
 assert all(A.sn(A.algebraic_area2(r))>0 for r in rr)
 chosen=max(rr,key=lambda b:A.algebraic_area2(b));assert len(chosen)>0
 rp=residual(lp,chosen);rq=residual(lq,chosen)
 assert all(A.sn(A.algebraic_area2(r))>0 for r in rp+rq) # no holes or pinches
 pfree=[U.clean(r)for r in rp];qfree=[U.clean(tuple(g(x)for x in r))for r in rq]
 print("common polygon, gaps",len(chosen),list(map(len,pfree)),list(map(len,qfree)),flush=True)
 ss={};tt={}
 for k,parts in X.items():
  if k=='C':s=U.clean(chosen);h=g
  else:
   rings=U.rings(parts);assert len(rings)==len(rings[0])==1
   s=rings[0][0];h=U.rdata(G[k])
  ss[k]=A.simple_ccw(s);tt[k]=A.simple_ccw(tuple(h(x)for x in s));assert U.area([ss[k]])==U.area([tt[k]])
 P,Q=A.regular(H.pent,5),A.regular(H.D,12);assert not A.sn(A.algebraic_area2(P)-6)and not A.sn(A.algebraic_area2(Q)-6)
 assert len(ss)==len(tt)==9
 A.covers(P,list(ss.values())+pfree);A.covers(Q,list(tt.values())+qfree)
 gap=U.area(pfree);assert gap==U.area(qfree)==3*H.ONE-U.area(list(ss.values()))==3*H.ONE-U.area(list(tt.values()))
 assert 86*H.ONE<1000*gap<87*H.ONE and 24*H.ONE<1000*(U.area(rs)-gap)<25*H.ONE
 print('C: domains',len(p),len(q),'transverse crossings',len(lp)-len(p),'common Jordan loops',list(map(len,rr)),flush=True)
 print('exact 9-piece partial: individual sides',[len(ss[k])for k in sorted(ss)],'gap',float(gap),'gain',float(U.area(rs)-gap),flush=True)
 print('source residual, side counts/areas',[(len(r),float(U.area([r])))for r in pfree]);print('target residual',[(len(r),float(U.area([r]))) for r in qfree],flush=True)
 return ss,tt,pfree,qfree,dict(G,C=iso.inv())
def output(bundle,svg=None,data=None):
 import json
 ss,tt,sf,tf,G=bundle
 if data:
  obj={'status':'exact positive partial packing, NOT nine-piece dissection','layout':'7201','seed':'CHECKPOINT-02: omit E, selector 0040000000','basis':'recut/field.py; entries = [positive denominator, [[basis index, integer numerator],...]]','directions':'maps carry pentagon source to dodecagon target: offset, unit complex vector, determinant','source':ss,'target':tt,'maps':{k:[g.v,g.u,g.f]for k,g in G.items()},'source_gaps':sf,'target_gaps':tf,'remaining':U.area(sf)}
  Path(data).write_text(json.dumps(obj,separators=(',',':'))+'\n')
 if not svg:return
 colors={'A':'#ce866e','B':'#84acc2','C':'#e5a92e','D':'#62938f','F':'#80ad86','G':'#c47e9d','H':'#d6c1ac','I':'#9293ba','J':'#8aaec1'}
 out=['<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 940 455"><defs><pattern id="gap" width="6" height="6" patternUnits="userSpaceOnUse" patternTransform="rotate(38)"><rect width="6" height="6" fill="#fbd8db"/><path d="M0 0V6" stroke="#af2645" stroke-width="2"/></pattern></defs><rect width="940" height="455" fill="#fffcf7"/><g font-family="DejaVu Sans, sans-serif" fill="#242d3a"><text x="28" y="37" font-size="23" font-weight="700">One new 15-sided piece with eight unchanged pieces</text><text x="28" y="66" font-size="15">7201/E  •  each side is packed with nine congruent Jordan polygons; hatched portions remain uncovered.</text></g>']
 for j,(par,ds,free) in enumerate(((H.pent,ss,sf),(H.D,tt,tf))):
  par=list(par);x=[float(p[0])for p in par];y=[float(p[1])for p in par];u=(max(x)+min(x))/2;v=(max(y)+min(y))/2
  def pts(q):return ' '.join(f'{230+467*j+145*(float(x)-u):.4f},{235-145*(float(y)-v):.4f}'for x,y in q)
  for k,r in ds.items():
   out.append(f'<polygon points="{pts(r)}" fill="{colors[k]}" stroke="#44505a" stroke-width="1.1" stroke-linejoin="round"/>')
  for r in free:out.append(f'<polygon points="{pts(r)}" fill="url(#gap)" stroke="#a82f45" stroke-width="1.1"/>')
  out.append(f'<polygon points="{pts(par)}" fill="none" stroke="#202d36" stroke-width="1.8" stroke-linejoin="round"/>')
 out.append('<g font-family="DejaVu Sans,sans-serif" font-size="15" fill="#293446"><rect x="30" y="410" width="21" height="16" fill="#e5a92e"/><text x="61" y="423">New C</text><rect x="150" y="410" width="21" height="16" fill="url(#gap)"/><text x="181" y="423">Five gaps per side; remaining area 0.0864900864006 out of 3. Not a complete dissection.</text></g></svg>')
 Path(svg).write_text('\n'.join(out)+'\n')
if __name__=='__main__':
 import argparse
 parser=argparse.ArgumentParser(description=__doc__);parser.add_argument('base',nargs='?');parser.add_argument('--svg');parser.add_argument('--json')
 args=parser.parse_args(saved[1:]);output(main(),args.svg,args.json)

