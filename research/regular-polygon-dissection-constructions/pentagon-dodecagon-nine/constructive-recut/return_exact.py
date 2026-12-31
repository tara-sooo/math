"""Exact cyclic H-augmentation, reconstructed in the fixed PT radical field.
Usage: python return_exact.py <pentagon-dodecagon-nine source root> <layout> <selector> <word> <period>
A word alternates NEW label, OLD target cell; its final OLD label is H.
Results certify a partial exchange, not a nine-piece dissection."""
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
if __name__=='__main__':
 tag,sc,w,d=sys.argv[2:6];d=int(d);data=setup(tag,sc)
 v,q,xs,ys=make(data,w,d);print('EXACT',tag,sc,w,'period',d,'sign',q[2],'return_linear',tuple(round(float(x),12) for x in q[1]),'vertices',len(v),'area',float(twice(v)/2),'share',float(twice(v)/twice(data[0]['H'])),'disjoint_source_and_target',len(xs),'H_correspondence',True)
