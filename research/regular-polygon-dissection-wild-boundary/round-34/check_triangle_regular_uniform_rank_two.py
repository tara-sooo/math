# Explicit equilateral-to-regular obstruction. See triangle_regular_explicit_rank_two.md.
# Python 3, NumPy integer vectorisation; predicates involve int64 (bounds documented in the paper).
from itertools import product
from fractions import Fraction as F
import numpy as np
D=1000000
RAD=1555000                        # R0=311/200 with coordinate scale D
V=((F(1),F(0)),(F(-1,2),F(1,2)),(F(-1,2),F(-1,2)))
def cm(z,w): return (z[0]*w[0]-3*z[1]*w[1],z[0]*w[1]+z[1]*w[0])
def neg(z):return (-z[0],-z[1])
def n2(x,y):return x*x+3*y*y
def tr(x,y):return np.minimum(RAD+2*x,np.minimum(RAD-x+3*y,RAD-x-3*y)) # 2D * triangle margin
def bits(u):return int.from_bytes(np.packbits(u,bitorder='little').tobytes(),'little')
def grid():
 xs=np.arange(-18,27,dtype=np.int64)*D//16
 ys=np.arange(-15,16,dtype=np.int64)*D//16
 X,Y=np.meshgrid(xs,ys); x=X.ravel();y=Y.ravel()
 a=tr(x,y)>2*1000;b=n2(x,y)<(D-1000)**2
 return ((x[a],y[a]),(x[b],y[b]))
def label(i,sign,h):
 u=((1-3*h*h)/(1+3*h*h),2*h/(1+3*h*h))
 y=neg(cm(V[i],cm(u,u)));g=neg(u if sign>0 else cm(cm(V[i],V[i]),u))
 return tuple(int(a*D//1) for a in (*y,*g))+(int(RAD*V[i][0]),int(RAD*V[i][1]),sign)
def fw(st,x,y):
 bx,by,au,av,vx,vy,s=st;xx=x-vx;yy=s*(y-vy)
 return bx+(au*xx-3*av*yy)//D,by+(au*yy+av*xx)//D
def inv(st,x,y):
 bx,by,au,av,vx,vy,s=st;xx=x-bx;yy=y-by
 return vx+(au*xx+3*av*yy)//D,vy+s*((au*yy-av*xx)//D)
from functools import lru_cache
def stage(Q,SG,inputs):
 src,tgt=grid();A=(8500000+Q-1)//Q+25000;C=2*A+1000
 # The paper bounds source/target and matrix roundoff gaps by A/D for a single comparison;
 # C/D covers two independently perturbed slots with extra slack.
 @lru_cache(None)
 def slot(i,q):
  st=label(i,SG[i],F(q,Q));p=fw(st,*src);z=inv(st,*tgt)
  return (st,p,z,bits(n2(*p)>(D+A)**2),bits(tr(*z)<-2*A),bits(n2(*p)<(D-A)**2),bits(tr(*z)>2*A))
 @lru_cache(None)
 def edge(i,j,qi,qj):
  a=slot(i,qi);b=slot(j,qj)
  return (bits(tr(*inv(b[0],*a[1]))<-2*C),bits(n2(*fw(b[0],*a[2]))>(D+C)**2))
 bad=[];ct=[0]*5
 for t in inputs:
  k=[slot(i,t[i]) for i in range(3)]
  if k[0][3]&k[1][3]&k[2][3]:ct[0]+=1;continue
  if k[0][4]&k[1][4]&k[2][4]:ct[1]+=1;continue
  p=[];z=[]
  for i in range(3):
   j=(i+1)%3;l=(i+2)%3
   a=edge(i,j,t[i],t[j]);b=edge(i,l,t[i],t[l])
   p.append(k[i][5]&a[0]&b[0]);z.append(k[i][6]&a[1]&b[1])
  if (p[0]&p[1])|(p[1]&p[2])|(p[2]&p[0]):ct[2]+=1;continue
  if (z[0]&z[1])|(z[1]&z[2])|(z[2]&z[0]):ct[3]+=1;continue
  bad.append(t);ct[4]+=1
 slot.cache_clear();edge.cache_clear()
 return bad,ct
def run(SG):
 Q=48;initial=range(-Q//3,Q//3+1);ins=product(initial,repeat=3)
 for depth in range(5):
  left,cts=stage(Q,SG,ins)
  print('sign',SG,'Q',Q,'[source-miss,target-miss,2-to-1,inverse-2-to-1,subdivide]',cts,flush=True)
  if not left:return
  Q*=3
  def subs(ls,q):
   for t in ls:
    for u in product((-1,0,1),repeat=3):
     n=tuple(3*a+b for a,b in zip(t,u))
     if all(abs(j)<=q//3 for j in n):yield n
  ins=subs(left,Q)
 raise AssertionError('surviving boxes: '+str(left[:4]))
if __name__=='__main__':
 for sig in ((1,1,1),(-1,1,1),(-1,-1,1),(-1,-1,-1)):run(sig)
