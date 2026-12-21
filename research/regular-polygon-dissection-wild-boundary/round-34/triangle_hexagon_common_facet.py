"""Triangle / hexagon, all three source tip images on one closed target facet."""
import math
from functools import lru_cache
from itertools import product
import numpy as np

B=1<<22 # all point/interval coordinates multiplied by B
TOL=700 # 1.67e-4 length units
def K(x,y=1):return (x*B)//y
def rt(k):return math.isqrt(k*B*B)
def rotq(z,w):return ((z[0]*w[0]-z[1]*w[1])//B,(z[0]*w[1]+z[1]*w[0])//B)
def bar(z):return z[0],-z[1]
def zadd(x,y):return x[0]+y[0],x[1]+y[1]
def zsub(x,y):return x[0]-y[0],x[1]-y[1]
omega=(-B//2,rt(3)//2)
S=[(B,B)]
for i in range(2):S.append(rotq(S[-1],omega))
T=[(B,0),(B//2,rt(3)//2),(-B//2,rt(3)//2),(-B,0),(-B//2,-rt(3)//2),(B//2,-rt(3)//2)]
sn=[(-x*B//rt(2),-y*B//rt(2)) for x,y in S]
tn=[(rt(3)//2,B//2),(0,B),(-rt(3)//2,B//2),(-rt(3)//2,-B//2),(0,-B),(rt(3)//2,-B//2)]
N=[np.asarray(sn,dtype=np.int64),np.asarray(tn,dtype=np.int64)];offset=(rt(2)//2,rt(3)//2)
def gap(tag,x,y):
    ns=N[tag]
    h=(ns[:,0:1]*x+ns[:,1:2]*y)//B
    return offset[tag]-np.max(h,axis=0)
def bit(V):return int.from_bytes(np.packbits(V,bitorder="little").tobytes(),"little")
PROBES=[]
for den in (24,):
    for tag in range(2):
        for x in range(-36,37):
            for y in range(-36,37):
                if gap(tag,np.array([K(x,den)],dtype=np.int64),np.array([K(y,den)],dtype=np.int64))[0]>TOL:PROBES.append([tag,x,y,den])
P=[[],[]]
for tag,x,y,d in PROBES:
    if (x,y,d) not in P[tag]:P[tag].append((x,y,d))
Z=[(np.array([K(x,d) for x,y,d in v],dtype=np.int64),np.array([K(y,d) for x,y,d in v],dtype=np.int64))for v in P]
ZS=[gap(i,*Z[i])>TOL for i in range(2)]
tv=(np.array([v[0] for v in T],dtype=np.int64),np.array([v[1] for v in T],dtype=np.int64))
@lru_cache(None)
def pre(m):
    i,ep,xlo,xhi,tlo,thi=m; n=tlo+thi;d=2*B;w=((B*(d*d-n*n))//(d*d+n*n),(2*B*n*d)//(d*d+n*n));v=S[i]
    U=(-v[0]*B//rt(2),-v[1]*B//rt(2));a=rotq((0,-B),w);F=rotq(a,bar(U) if ep==1 else U)
    return F,v,((xlo+xhi)//2,rt(3)//2),(thi-tlo,xhi-xlo)
def mov(m,fromtag,z):
    (a,b),v,y,dy=pre(m);ep=m[1]
    if fromtag==0:
        X=z[0]-v[0];Y=ep*(z[1]-v[1]);return (a*X-b*Y)//B+y[0],(b*X+a*Y)//B+y[1]
    X=z[0]-y[0];Y=z[1]-y[1];return (a*X+b*Y)//B+v[0],ep*((-b*X+a*Y)//B)+v[1]
def rad(m,fromtag,z):
    mat,v,y,(dy,dx)=pre(m);at=y if fromtag else v
    l=np.abs(z[0]-at[0])+np.abs(z[1]-at[1])+TOL
    return (dy*l)//B+(dx+1)//2+TOL
@lru_cache(None)
def first(m,tag):
    z=Z[tag];u=mov(m,tag,z);err=rad(m,tag,z);v=gap(1-tag,*u)
    return u,err,bit((v>err)&ZS[tag]),bit((v< -err)&ZS[tag])
@lru_cache(None)
def missvertex(m):
    z=tv;u=mov(m,1,z);err=rad(m,1,z);v=gap(0,*u)
    return sum((1<<i) for i in range(6) if v[i]<-err[i])
@lru_cache(None)
def cross(m,n,tag):
    u,err,ins,out=first(m,tag);v=mov(n,1-tag,u);d=gap(tag,*v);e2=err+rad(n,1-tag,u)
    return bit(d< -e2)

FX=np.asarray([[K(x,1000),K(y,1000)] for x,y in [
(-374,-386),(-321,-499),(-356,-554),(189,-305),(477,-460),
(-370,-390),(-350,-510),(210,-300),(440,-425),(320,-380)]],dtype=np.int64)
FZ=(FX[:,0],FX[:,1])
def apart(x,ex,y,ey):
    return np.maximum(np.abs(x[0]-y[0]),np.abs(x[1]-y[1]))>ex+ey+TOL
def fork(m):
    z=FZ;start=gap(0,*z)>TOL
    aa=[];ok=[];no=[];leaves={}
    for i in range(3):
        y=mov(m[i],0,z);e=rad(m[i],0,z);a=gap(1,*y)
        aa.append((y,e));ok.append(a>e);no.append(a< -e)
        for k in range(3):
            if k==i:continue
            x=mov(m[k],1,y);v=e+rad(m[k],1,y);cond=(gap(0,*x)>v)&apart(x,v,z,TOL)
            for ell in range(3):
                if ell==k:continue
                w=mov(m[ell],0,x);err=v+rad(m[ell],0,x)
                cond&=gap(1,*w)< -err
            leaves[i,k]=(x,v,cond)
    for i,j,k in ((0,1,2),(0,2,1),(1,2,0)):
        active=start&ok[i]&ok[j]&no[k]&apart(*aa[i],*aa[j])
        if not np.any(active):continue
        for a in range(3):
            if a==i:continue
            for b in range(3):
                if b==j:continue
                x,ex,px=leaves[i,a];y,ey,py=leaves[j,b]
                if np.any(active&px&py&apart(x,ex,y,ey)):return True
    return False

def rejects(m,unique):
    verts=[missvertex(z) for z in m]
    if verts[0]&verts[1]&verts[2]:return 1
    for tag in range(2):
        a=[first(z,tag) for z in m]
        if a[0][3]&a[1][3]&a[2][3]:return 2
        f=[]
        for i,z in enumerate(m):
            f.append(a[i][2]&cross(z,m[(i+1)%3],tag)&cross(z,m[(i+2)%3],tag))
        if (f[0]&f[1])|(f[0]&f[2])|(f[1]&f[2]):return 3
    if fork(m):return 4
    return 0
def run(sg,rep,depth):
    xi=K(578,1000)+1
    xl=K(57734,100000)
    xh=K(57736,100000)+1
    X=(-B//2,B//2);F=(-xi,xi);R=(xl,xh);L=(-xh,-xl);Z=(0,0)
    if rep:parts=[((-B//2,-B//2),R),((-B//2,-B//2),Z),(X,F)]
    else:parts=[(X,R),(X,L),(X,F)]
    st=[(tuple((i,sg[i],*p[0],*p[1]) for i,p in enumerate(parts)),0)]
    stat=[0]*5;high=0;bad=[]
    while st:
        m,d=st.pop();high=max(high,d);r=rejects(m,None);stat[r]+=1
        if r:continue
        if d>=depth:bad.append(m);break
        _,i,k=max((z[k+1]-z[k],-i,-k) for i,z in enumerate(m) for k in (2,4));i=-i;k=-k;z=m[i];mid=(z[k]+z[k+1])//2
        if z[k+1]-z[k]<=1:bad.append(m);break
        for lo,hi in [(z[k],mid),(mid,z[k+1])]:
            nz=z[:k]+(lo,hi)+z[k+2:];st.append((m[:i]+(nz,)+m[i+1:],d+1))
    return stat,high,bad
if __name__=='__main__':
    sums=[0]*5;maximum=0
    for rep in range(2):
        local=[0]*5;hmax=0
        for k in range(8):
            sg=tuple((-1 if k&(1<<i) else 1) for i in range(3))
            stat,h,bad=run(sg,rep,26)
            assert not bad,(k,rep,bad)
            assert sum(stat[1:])==stat[0]+1
            local=[a+b for a,b in zip(local,stat)];hmax=max(hmax,h)
            first.cache_clear();pre.cache_clear();cross.cache_clear();missvertex.cache_clear()
        print(rep,local,hmax,flush=True)
        sums=[a+b for a,b in zip(sums,local)];maximum=max(maximum,hmax)
    print('total',sums,'height',maximum)
