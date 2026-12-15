#!/usr/bin/env python3
from fractions import Fraction as F
import exact_flux as e
# A vertical relaxation counter-datum to automatic saturation+projection-connectedness exclusion.
e.setup(2,1);E=e.E;c=E(0);C=E(F(1,3));assert e.valid(c,C)
H,W,K=e.H,e.W,e.K
# Max mass of each allowed edge from source height y is minimum of these affine functions within each width cell.
def forms(y,sign):
 p=lambda z:e.p(z-c,sign);q=lambda z:e.q(z-C)
 def P(n):
  t=y+n
  return e.p(t-c,sign)+e.p(t+c,sign)-e.q(t-C)-e.q(t+C)
 f=sum((P(n) for n in range(-8,1)),E(0));fp=f-P(0)
 # y -> y, y+1, -y. Reflected source width one-sided uses reversed physical direction.
 a=e.p(y-c,sign); r=e.q(y-C); s=e.q(-y-C)
 return ((a,a-f,r,r-fp),(a,e.q(y+1-C),f+e.p(y+1+c,sign),f+s),(a,a-f,s,s+f))
marks={-H,H}
# Every base break of y+n +/- centres, including y+1 for a target.
for n in range(-8,3):
 for r in [-H,E(0),H]:
  for z in (r+c-n,r-c-n):
   if -H<z<H:marks.add(z)
 for r in [-W,-K,K,W]:
  for z in (r+C-n,r-C-n):
   if -H<z<H:marks.add(z)
marks=sorted(marks)
for i,name in enumerate(['id','g','h']):
 pieces=[]
 for a,b in zip(marks,marks[1:]):
  x=(2*a+b)/3;y=(a+2*b)/3;lo,hi=a,b
  for vx,vy in zip(forms(x,1)[i],forms(y,1)[i]):
   if vx==vy:
    if vx<=0:lo=hi;break
   else:
    z=x-vx*(y-x)/(vy-vx)
    if vy>vx:lo=max(lo,z)
    else:hi=min(hi,z)
    if lo>=hi:break
  if lo<hi:pieces.append((lo,hi))
 # Merge adjacent intervals only if their joining point has positive edge max on both sides.
 merged=[]
 for a,b in pieces:
  if merged and merged[-1][1]==a and all(v>0 for s in (-1,1) for v in forms(a,s)[i]):merged[-1]=(merged[-1][0],b)
  else:merged.append((a,b))
 print(name,'positive intervals:',[(str(a),str(b)) for a,b in merged], 'approx',[(a.approx(),b.approx()) for a,b in merged])
