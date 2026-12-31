"""Certified standard-H partial transport, row 7 at phase 39/50.
Usage: python3 h_identity39.py BASE [--svg output.svg]
BASE is the fixed pentagon-dodecagon-nine directory. Standard library only.
This is not a nine-piece construction. The equality is pointwise, not just setwise.
"""
from pathlib import Path
import sys,os
sys.path.insert(0,str(Path(sys.argv[1])/'orbit'))
from poses import *
from pack import inverse
E=((ZERO,ZERO),(ONE,ZERO),1)
def lin(r,e,z):
 a,b=r;x,y=z
 return (a*x-e*b*y,b*x+e*a*y)
def ev(f,z):return add(f[0],lin(f[1],f[2],z))
def prod(f,g):return ev(f,g[0]),lin(f[1],f[2],g[1]),f[2]*g[2]
def poly(f,p):
 v=tuple(ev(f,z) for z in p)
 return v if f[2]==1 else v[::-1]
def inct(p,q):return not p or twice(clip(p,q))==twice(p)
def norm(p):
 p=tuple(dict.fromkeys(p))
 while True:
  n=len(p);ii=next((i for i in range(n) if not det(sub(p[i],p[i-1]),sub(p[(i+1)%n],p[i]))),-1)
  if ii<0:break
  p=p[:ii]+p[ii+1:]
 return p
def setup(tag,sc):
 row,j,b,f=map(int,tag);aa,bb=variants(cells(row,phase(row,CASES[row][j])),b,f)
 al='ABCDEFGHIJ';s=dict(zip(al,aa));t=dict(zip(al,bb));g={};g0={}
 for i,k in enumerate(al):
  vv=list(matches(s[k],t[k]));g[k]=vv[int(sc[i])];g0[k]=inverse(g[k])
  assert prod(g[k],g0[k])==prod(g0[k],g[k])==E
 return s,t,g,g0
def make(data,w,d):
 s,t,g,g0=data;p=s['H'];u=E;pos=[]
 assert w[-1]=='H' and len(w)%2==0
 old='H'
 for i,j in zip(w[::2],w[1::2]):
  out=prod(g[i],u);p=norm(clip(p,poly(inverse(out),t[j])))
  assert twice(p)>0
  pos.append((i,old,u,out));u=prod(g0[j],out);old=j
 q=u;h=E;v=p
 for k in range(d):
  h=prod(q,h)
  if k+1<d:assert h!=E
  v=norm(clip(v,poly(h,p)));assert twice(v)>0
 assert h==E
 assert set(poly(q,v))==set(v)
 xs=[];ys=[]
 for i,old,u,out in pos:
  a,b=poly(u,v),poly(out,v)
  assert inct(a,s[old]) and inct(b,t[w[2*len(xs)+1]])
  assert set(poly(g[i],a))==set(b)
  assert not any(twice(clip(a,z)) for z in xs)
  assert not any(twice(clip(b,z)) for z in ys)
  if ys:assert set(poly(g[old],a))==set(ys[-1])
  xs.append(a);ys.append(b)
 assert set(poly(g['H'],xs[0]))==set(ys[-1])
 return v,q,xs,ys
# Static source sufficient for replay. All geometry comes from the pinned PT tower; no third-party Python packages.
def case39():
 tau=39*ONE/50
 row,back,flip,sc=7,0,1,'0140000000'
 old=cells(row,tau)
 aa,bb=variants(old,back,flip)
 alpha='ABCDEFGHIJ';s=dict(zip(alpha,aa));t=dict(zip(alpha,bb));g={};r={}
 for n,k in enumerate(alpha):
  mm=list(matches(s[k],t[k]));g[k]=mm[int(sc[n])];r[k]=inverse(g[k])
  assert prod(g[k],r[k])==prod(r[k],g[k])==E
  assert set(poly(g[k],s[k]))==set(t[k])
 assert len(aa)==len(bb)==10 and sum((twice(p)for p in aa),ZERO)==6*ONE
 assert sum((twice(p)for p in bb),ZERO)==6*ONE
 return s,t,g,r
def svgout(s,t,g,xs,ys,w,fn):
 sets=(s,t); X=(xs,ys)
 def outline(q,project):return ' '.join('%.3f,%.3f'%project(z) for z in q)
 o=['<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 1240 620"><title>True standard-H patch transport at phase 39/50: verified partial exchange</title><rect width="1240" height="620" fill="#f9faf6"/><g font-family="DejaVu Sans,sans-serif" fill="#183643">','<text x="45" y="49" font-size="29" font-weight="700">One H patch returns point for point</text><text x="46" y="84" font-size="16">row 7 / phase 39/50 / selector 014 · twelve transports · verified partial exchange, not a nine-piece dissection</text>','<path d="M45 104H1195" stroke="#8b9c9a"/>']
 for side,(old,steps) in enumerate(zip(sets,X)):
  vv=[z for p in old.values() for z in p];xx=[float(z[0])for z in vv];yy=[float(z[1])for z in vv];mx=(min(xx)+max(xx))/2;my=(min(yy)+max(yy))/2
  def project(z):return (310+610*side+180*(float(z[0])-mx),325-180*(float(z[1])-my))
  for k,p in old.items():
   c='#dcebe3' if k in 'BCFIJ' else '#f7dba5' if k=='H' else '#d4dbe0'
   o.append(f'<polygon points="{outline(p,project)}" fill="{c}" stroke="#597379" stroke-width="1.4"/>')
  for it,p in enumerate(steps):
   c=('#d94539' if it==0 and side==0 or it+1==len(steps) and side==1 else '#535b94')
   o.append(f'<polygon points="{outline(p,project)}" fill="{c}" stroke="#23323b" stroke-width="0.8"/>')
  o.append(f'<text x="{310+610*side}" y="532" text-anchor="middle" font-size="16">'+('PENTAGON SOURCE' if not side else 'DODECAGON TARGET')+'</text>')
 o.extend(['<path d="M45 550H1195" stroke="#8b9c9a"/>','<text x="46" y="578" font-size="15">Red: the corresponding start/finish patch. Indigo: all intermediate transfers, drawn at their exact relative positions.</text>','<text x="46" y="601" font-size="15">The red quadrilateral is 0.8604105% of the old H. This is a strictly verified partial matching, not completion.</text>','</g></svg>'])
 Path(fn).write_text('\n'.join(o)+'\n')
if __name__=='__main__':
 data=case39();s,t,g,r=data;w='BFBJBIFJCIFJBIBFBJCBCFBH'
 v,q,xs,ys=make(data,w,1)
 assert q==E and len(v)==4 and len(xs)==len(ys)==12
 area0=twice(v)/2;ratio=twice(v)/twice(s['H'])
 assert 8093978*ONE/10**10<area0<8093979*ONE/10**10
 assert 8604105*ONE/10**9<ratio<8604106*ONE/10**9
 def inpolygon(z,p):return all(det(sub(b,a),sub(z,a)).sign()>=0 for a,b in edges(p))
 corners=[i for i,z in enumerate(s['H']) if inpolygon(z,v)]
 print('EXACT_PARTIAL_NONRECORD tau=39/50 selector=0140000000',w,'q=id','initial_polygon=4','12 source, 12 target interior-disjoint','H_area_fixed',float(area0),'H_share',float(ratio),'H_corners_in_patch',corners)
 if len(sys.argv)>=4 and sys.argv[2]=='--svg':svgout(s,t,g,xs,ys,w,sys.argv[3])
