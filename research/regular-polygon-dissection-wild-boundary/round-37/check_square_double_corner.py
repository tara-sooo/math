"""Exact interval certificate for two triangle tips on square corners.
Run with Python 3 and NumPy. Integers in the probe arrays are signed int64.
"""
import sys, math, itertools, time
from fractions import Fraction as Q
from collections import Counter
import numpy as np
D=1<<22
H=math.isqrt(math.isqrt(3*D**4))
L=math.isqrt(math.isqrt(16*D**4//3))
P=math.isqrt(3*D*D)
V=((0,0),(L,0),(L//2,H))
K=((0,0),(D,0),(D,D),(0,D))
def tri(x,y):
 return np.minimum(y,np.minimum((P*x-D*y)//(2*D),(P*(L-x)-D*y)//(2*D)))
def sq(x,y):
 return np.minimum(np.minimum(x,D-x),np.minimum(y,D-y))
def fc(z):return z.numerator//z.denominator
def cdiv(z):return -fc(-z)
# 30 degree increments; approximate sin/cos to <2/D.
def sc(deg):
 cos=(D,P//2,D//2,0,-D//2,-(P//2),-D,-(P//2),-D//2,0,D//2,P//2)
 i=(deg//30)%12
 return (cos[i],cos[(3-i)%12])
def at(i,sign,y,ab):
 # first corner A direction 30 or 60; second B direction 150 or 120
 ang=((30,60),(150,120))[i][ab]
 c,s=sc(ang-sign*(30,150)[i])
 return (*V[i],*K[y],c,s,sign)
def fw(z,x,y):
 vx,vy,bx,by,c,s,g=z;x=x-vx;y=g*(y-vy)
 return bx+(c*x-s*y)//D,by+(s*x+c*y)//D
def inv(z,x,y):
 vx,vy,bx,by,c,s,g=z;x=x-bx;y=y-by
 return vx+(c*x+s*y)//D,vy+g*((c*y-s*x)//D)
def free(sign,quarter,C):
 x,y,u=C
 co=(1-u*u)/(1+u*u);si=2*u/(1+u*u)
 for _ in range(quarter):co,si=-si,co
 return (*V[2],fc(x*D),fc(y*D),fc(co*D),fc(si*D),sign)
def probes(lev):
 coords=np.arange(lev*2+1,dtype=np.int64)*D//lev
 x,y=np.meshgrid(coords,coords);x=x.ravel();y=y.ravel()
 bs=tri(x,y)>32;bt=sq(x,y)>32
 S=list(zip(x[bs].tolist(),y[bs].tolist()));T=list(zip(x[bt].tolist(),y[bt].tolist()))
 # rational points just inside all true sides, and triangulated grid
 for i in range(lev+1):
  for j in range(lev+1-i):
   k=lev-i-j
   xx=(i*V[0][0]+j*V[1][0]+k*V[2][0])//lev
   yy=(i*V[0][1]+j*V[1][1]+k*V[2][1])//lev
   cen=(L//2,H//3);q=(xx+(cen[0]-xx)//256,yy+(cen[1]-yy)//256)
   if tri(*q)>32:S.append(q)
 for i in range(lev+1):
  u=D//512+(D-2*(D//512))*i//lev;w=D//512
  T.extend(((u,w),(u,D-w),(w,u),(D-w,u)))
 def pack(a):return tuple(np.array(b,dtype=np.int64) for b in zip(*sorted(set(a))))
 return pack(S),pack(T)
def static(sg,a,b,lev):
 st=[at(0,sg[0],0,a),at(1,sg[1],1,b)]
 # the four vertices must be seen from a different apex; only these two anchors can count the following ones
 ct={ (1,3)[a],(0,2)[b]}; require=sorted(set(range(4))-ct)
 S,T=probes(lev)
 p=[fw(z,*S) for z in st];q=[inv(z,*T) for z in st]
 return st,require,S,T,p,q
def cut(data,sg,quarter,box,deep=False):
 C=[(a+b)/2 for a,b in box];r=[(b-a)/2 for a,b in box]
 # upper motion error times D; includes approximations of V, transform & signed tests.
 e=64+cdiv(D*(r[0]+r[1]+4*r[2]));E=(64,64,e)
 st0,require,S,T,p0,q0=data;z=free(sg[2],quarter,C);st=st0+[z]
 for k in require:
  if tri(*inv(z,*K[k])) < -e:return 1
 p=p0+[fw(z,*S)];q=q0+[inv(z,*T)]
 for side,(rt,out,fn,rev,sd,od) in enumerate(((S,p,fw,inv,tri,sq),(T,q,inv,fw,sq,tri))):
  sdval=[od(*p1) for p1 in out]
  if np.any((sdval[0]<-E[0])&(sdval[1]<-E[1])&(sdval[2]<-E[2])):return 2+side
  forced=[]
  for i in range(3):
   g=(sdval[i]>E[i]);js=[j for j in range(3) if j!=i]
   for j in js:
    if not np.any(g):break
    # legal first image is interior to opposite host; compose Lipschitz error.
    g=g&(sd(*rev(st[j],*out[i])) < -(E[i]+E[j]+32))
   forced.append(g)
  if np.any((forced[0]&forced[1])|(forced[0]&forced[2])|(forced[1]&forced[2])):return 4+side
 if deep:
  # On each recursively tested path the incoming intermediate point is assumed to be within its actual host.
  # abs-error grows by E[i]+32 per step; a proven different forced partner rules out the incoming edge.
  def bad(x,y,err,i,side,depth):
   fn=inv if side else fw; rg=sq if side else tri
   og=tri if side else sq
   xx,yy=fn(st[i],x,y);err=err+E[i]+32
   no=og(xx,yy)<-err
   if depth==0 or np.all(no):return no
   rv=fw if side else inv
   for j in range(3):
    if j==i:continue
    xxx,yyy=rv(st[j],xx,yy);e2=err+E[j]+32
    yes=rg(xxx,yyy)>e2
    if not np.any(yes&(~no)):continue
    for k in range(3):
     if k!=j:yes=yes&bad(xxx,yyy,e2,k,side,depth-1)
    no=no|yes
   return no
  for side,rt in enumerate((S,T)):
   no=bad(*rt,0,0,side,deep)
   if np.any(no):
    no=no&bad(*rt,0,1,side,deep)
    if np.any(no) and np.any(no&bad(*rt,0,2,side,deep)):return 6+side
 return 0
def run(a,b,sg,quarter,maxdepth=27,lev=16):
 dat=static(sg,a,b,lev)
 q=((Q(0),Q(1)),(Q(0),Q(1)),(Q(-1,2),Q(1,2)))
 stack=[(q,0)];stats=Counter();m=0;bad=0
 while stack:
  box,k=stack.pop();m=max(m,k)
  c=cut(dat,sg,quarter,box,0 if k<12 else (1 if k<21 else 2));
  if c==0 and k>=25:
   if 'highdat' not in locals():highdat=static(sg,a,b,32)
   c=cut(highdat,sg,quarter,box,2 if k<29 else 3)
  stats[c]+=1
  if c:continue
  if k>=maxdepth:
   bad+=1
   if bad<4:print('SURV',k,[[float(x) for x in a] for a in box], flush=True)
   continue
  axis=max(range(3),key=lambda j:(box[j][1]-box[j][0])*(1,1,4)[j])
  l,h=box[axis];mid=(l+h)/2
  for u,v in [(l,mid),(mid,h)]:
   stack.append((box[:axis]+((u,v),)+box[axis+1:],k+1))
 return m,bad,sum(stats.values()),stats
if __name__=='__main__':
 total=Counter(); terminals=0; depth=0; count=0
 for a,b in itertools.product(range(2),repeat=2):
  for sg in itertools.product((1,-1),repeat=3):
   for j in range(4):
    d,u,t,st=run(a,b,sg,j,36);total.update(st);terminals+=u;depth=max(depth,d);count+=t
    if u: print("open",a,b,sg,j,u,flush=True)
   print("row",a,b,sg,count,depth,terminals,flush=True)
 print("ALL",sum(total.values()),dict(sorted(total.items())),depth,terminals,flush=True)
 assert not terminals
