#!/usr/bin/env python3
"""Exact 4-piece partial transfer between regular 12- and 5-gons.
Run with --field pointing to the fixed project's recut/field.py, pure Python.
Only --svg rendering calls float; the certificate replay uses no tolerances.
"""
import argparse, importlib.util,json
from pathlib import Path
from collections import Counter
from itertools import combinations
ap=argparse.ArgumentParser();ap.add_argument('--field',type=Path);ap.add_argument('--svg',type=Path);ap.add_argument('--print-material',action='store_true');a=ap.parse_args()
base=Path(__file__).resolve().parent
fp=a.field or next((p for here in [base,*base.parents]for p in [here/'recut'/'field.py',here/'pentagon-dodecagon-nine'/'recut'/'field.py']if p.is_file()),None)
if fp is None:ap.error('use --field path/to/pentagon-dodecagon-nine/recut/field.py')
spec=importlib.util.spec_from_file_location('algebra',fp);F=importlib.util.module_from_spec(spec);spec.loader.exec_module(F)
Z,O,s,q=F.ZERO,F.ONE,F.s,F.q;H=O/2;G=F.r3/2
add=lambda a,b:(a[0]+b[0],a[1]+b[1]);sub=lambda a,b:(a[0]-b[0],a[1]-b[1]);sc=lambda k,a:(k*a[0],k*a[1])
conj=lambda p:(p[0],-p[1]);det=lambda p,v:p[0]*v[1]-p[1]*v[0];dot=lambda p,v:p[0]*v[0]+p[1]*v[1]
def edges(v):return zip(v,v[1:]+v[:1])
def ar(v):return sum((det(x,y)for x,y in edges(v)),Z)/2
def cc(v):return v if ar(v)>0 else v[::-1]
def orient(p,q,r):return det(sub(q,p),sub(r,p)).sign()
def on(p,q,r):return not orient(p,q,r)and dot(sub(r,p),sub(r,q)).sign()<=0
def ix(e,f):
 p,a=e;q,b=f;u=sub(a,p);v=sub(b,q);d=det(u,v);assert d
 return add(p,sc(det(sub(q,p),v)/d,u))
def chk_simple(g):
 assert len(g)>=3 and len(set(g))==len(g) and ar(g)>0
 E=list(edges(g));n=len(g)
 for i,(a,b)in enumerate(E):
  c=g[(i+2)%n];assert orient(a,b,c)or dot(sub(b,a),sub(c,b)).sign()>0
  for j in range(i+2,n):
   if i==0 and j==n-1:continue
   c,d=E[j];xx=orient(a,b,c)*orient(a,b,d);yy=orient(c,d,a)*orient(c,d,b)
   assert not(xx<0 and yy<0)and not any((on(a,b,c),on(a,b,d),on(c,d,a),on(c,d,b)))
def net(cycles):
 count=Counter()
 for sign,v in cycles:
  for a,b in edges(v):
   u=sub(b,a);key=(0,u[1]/u[0])if u[0]else (1,Z)
   count[key,a]+=sign;count[key,b]-=sign
 return {k:n for k,n in count.items()if n}
def partition(par,fs):
 chk_simple(par)
 for g in fs:
  chk_simple(g)
  assert all(orient(x,y,z)>=0 for x,y in edges(par)for z in g)
 assert not net([(-1,par)]+[(1,g)for g in fs])
 assert sum(map(ar,fs),Z)==ar(par)
 # CCW Jordan polygon winding numbers are 1 in their interiors, 0 exterior.
 # Equal boundary 1-chains imply equal winding numbers off every boundary.
 # Interior overlaps and relatively open uncovered sets are therefore impossible;
 # taking closures gives full closed coverage, including the parent boundary.
c36=(O+F.r5)/4;sn36=q*c36;apot=s/(2*q);R=s/(2*sn36);c72=(F.r5-O)/4;sn72=2*sn36*c36
Q=[(Z,-apot),(s/2,-apot),(s/2+s*c72,-apot+s*sn72),(Z,R)]
P=cc(Q+[sc(-1,conj(z))for z in Q[-2:0:-1]])
d=[(O,Z),(G,H),(H,G),(Z,O),(-H,G),(-G,H),(-O,Z),(-G,-H),(-H,-G),(Z,-O),(H,-G),(G,-H)]
U=sub(Q[2],Q[0]);V=sub(Q[3],Q[1]);c=add(Q[0],Q[1]);t=sc(O/10,U)
# A=(+Q); B_ij=c+iU+jV-Q. Exact dodecagon centre t.
def tr(v,w):return [add(z,w)for z in v]
D=tr(d,t);d1=tr(D,sc(-1,U));d2=tr(D,sub(U,V))
ijk=[(1,0,0),(-1,0,1),(-1,1,0),(-1,1,1)];sourceHL=[];motion=[]
for f,i,j in ijk:
 v=add(add(sc(i,U),sc(j,V)),(Z,Z)if f==1 else c);tile=tr([sc(f,z)for z in Q],v);sourceHL.append(tile)
 # Source to right half for +Q, left half for -Q tiles.
 motion.append((False,sc(-1,v))if f==1 else (True,sc(-1,conj(v))))
def move(i,x):
 mirror,v=motion[i];return add(conj(x)if mirror else x,v)
def lines(polys):return [e for q in polys for e in edges(q)]
L=lines([D,d1,d2]+sourceHL);data=json.loads((base/'incidence.json').read_text())
def replay(L,F):return [cc([ix(L[i],L[j])for i,j in row])for row in F]
S=replay(L,data['source_kept']);A=replay(L,data['source_residuals']);T=[cc([move(i,z)for z in g])for i,g in enumerate(S)]
J=lines([P]+T);B=replay(J,data['target_residuals'])
assert ar(P)==ar(D)==3*O and len(S)==4 and len(A)==2 and len(B)==4
# Exact regularity, not inferred from a graphic: remove collinear bottom midpoint.
p5=P[1:];assert len(p5)==5
def regular(v):
 vec=[sub(y,x)for x,y in edges(v)];n=len(v);return len({dot(x,x)for x in vec})==1 and len({(dot(vec[i],vec[(i+1)%n]),det(vec[i],vec[(i+1)%n]))for i in range(n)})==1
assert regular(p5)and regular(D);partition(D,S+A);partition(P,T+B)
assert all(ar(x)==ar(y)for x,y in zip(S,T));assert sum(map(ar,A),Z)==sum(map(ar,B),Z)
# Distinct residual polygons are strictly separated, not edges of a single residual.
for rr in (A,B):
 for g,h in combinations(rr,2):
  for p0,p1 in edges(g):
   for w0,w1 in edges(h):
    assert not any((on(p0,p1,w0),on(p0,p1,w1),on(w0,w1,p0),on(w0,w1,p1)))
    assert not(orient(p0,p1,w0)*orient(p0,p1,w1)<0 and orient(w0,w1,p0)*orient(w0,w1,p1)<0)

print('EXACT PASS: regular 12 and 5, area 3 each; 4 isometric Jordan pieces, residual components: 2 and 4; exact closed partitions. NOT a nine-piece dissection.')
if a.print_material:
 print(json.dumps({'t':t,'U':U,'V':V,'parents':[D,P],'kept_source':S,'kept_target':T,'motions':motion,'residual_source':A,'residual_target':B}))
if a.svg:
 def coord(z,dx,ox,oy):return (dx+125*(float(z[0])-ox),182-125*(float(z[1])-oy))
 col=['#88c999','#9bbbe5','#dbbe84','#bd9bd4'];shade=['#fff4ef','#ffe0d5','#ffc6b3','#ffad94'];s0=['<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 690 360" height="360" width="690"><rect width="100%" height="100%" fill="#fdfcf8"/>','<g font-family="sans-serif" fill="#202a36" text-anchor="middle"><text x="170" y="29" font-size="18">Regular dodecagon</text><text x="515" y="29" font-size="18">Regular pentagon</text>']
 for pp,fs,rr,dx,ox,oy in [(D,S,A,170,float(t[0]),float(t[1])),(P,T,B,515,0.,.045)]:
  for j,g in enumerate(fs+rr):
   vv=[coord(w,dx,ox,oy)for w in g];p=' '.join('%.3f,%.3f'%xy for xy in vv);lab=str(j+1)if j<4 else ('L'if dx==170 else 'G')+str(j-3)
   s0.append('<polygon points="%s" fill="%s" stroke="#263749" stroke-width="1.4" stroke-linejoin="round"><title>%s</title></polygon>'%(p,col[j]if j<4 else shade[j-4],lab))
  for j,g in enumerate(fs):
   x,y=coord(sc(O/len(g),(sum((v[0]for v in g),Z),sum((v[1]for v in g),Z))),dx,ox,oy);s0.append('<text x="%.2f" y="%.2f" fill="#233445" font-size="13" dominant-baseline="central">%d</text>'%(x,y,j+1))
 s0.append('<text x="345" y="342" font-size="13">Same labels: verified congruent pieces. Warm shading: material still to dissect.</text></g></svg>');a.svg.write_text('\n'.join(s0)+'\n')
