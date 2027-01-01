#!/usr/bin/env python3
"""Mod-p homogeneous moment tests for two arbitrary pieces on residual parents
after fixing two of the canonical square/octagon pentagons. All matrix entries
reduce exact integrals in Q(a), a^2=2(1+sqrt2), at the displayed prime/root.
A full column rank in degree D is a characteristic-zero certificate too."""
import math, itertools, sys, os, subprocess, argparse
from functools import lru_cache
from collections import defaultdict
def params(p):
 for s in range(1,p):
  if s*s%p!=2:continue
  for a in range(p):
   if a*a%p==2*(1+s)%p:return s,a
def add(p,q):return(p[0]+q[0],p[1]+q[1])
def sc(c,p):return(c*p[0],c*p[1])
def R(p):return(-p[1],p[0])
def RR(P,k):
 for _ in range(k):P=list(map(R,P))
 return P
def geom(p,oa,ob):
    s,a=params(p);inv=lambda x:pow(x%p,-1,p);two=inv(2);b=(1+s)%p
    q=(inv(s*b),a*inv(s*b));C=(-a*two,a*two);T=(two,a*two);L=R(T)
    Q=[q,R(q),sc(-1,q),sc(-1,R(q))];P=[C,T,q,R(q),L][::-1]
    tr=((1-a)*two,(1+a)*two);Y=[add(tr,sc(-1,z)) for z in P]
    q0=(two,two);Q0=[q0,R(q0),sc(-1,q0),sc(-1,R(q0))]
    A=[Q,P,RR(P,1+oa)];B=[Q0,Y,RR(Y,1+ob)]
    return [[[(x%p,y%p) for x,y in z] for z in G] for G in (A,B)]
def integrals(p,G,N):
    # fan triangles from zero, signed determinant; exact simplex integrals.
    ft=[math.factorial(j)%p for j in range(2*N+3)]
    ans={}
    for i in range(N+1):
      for j in range(N+1-i):
        tot=0;den=pow(ft[i+j+2],-1,p)
        for P in G:
         for (x,y),(u,v) in zip(P,P[1:]+P[:1]):
          det=x*v-y*u
          h=sum(math.comb(i,a)*math.comb(j,b)*pow(x,a,p)*pow(u,i-a,p)*pow(y,b,p)*pow(v,j-b,p)*ft[a+b]*ft[i+j-a-b] for a in range(i+1) for b in range(j+1))
          tot+=det*h
        ans[i,j]=tot*den%p
    return ans
def centermom(p,G,N):
    J=integrals(p,G,1);mass=J[0,0];i=pow(mass,-1,p);cx,cy=J[1,0]*i%p,J[0,1]*i%p
    G=[[((x-cx)%p,(y-cy)%p) for x,y in P] for P in G]
    M=integrals(p,G,2*N)
    assert M[0,0]==mass and M[1,0]==M[0,1]==0
    mu=(M[2,0]+M[0,2])*i%p
    return M,mu
def rad(p,M,mu,k):
    D={}
    for a in range(k+1):
     for b in range(k+1-a):
      r=k-a-b
      integ=sum(math.comb(r,t)*math.comb(t,j)*pow(-mu,r-t,p)*M[a+2*j,b+2*(t-j)] for t in range(r+1) for j in range(t+1))%p
      D[a,b]=math.comb(k,a)*math.comb(k-a,b)*(-2)**(a+b)*integ%p
    return D
def forms(p,oa,ob,N):
    A,B=geom(p,oa,ob)
    (M,m),(L,l)=(centermom(p,g,N) for g in (A,B));assert M[0,0]==L[0,0]
    f=[{(2,0,0,0,0):1,(0,2,0,0,0):1,(0,0,2,0,0):-1,(0,0,0,2,0):-1,(0,0,0,0,2):m-l}]
    for k in range(2,N+1):
      a,b=rad(p,M,m,k),rad(p,L,l,k)
      # Homogenize at the exact degree. When both shapes are centrally
      # symmetric, every term of odd degree in the center is identically 0.
      k0=k-1 if oa==ob==1 and k%2 else k
      poly=defaultdict(int)
      for (i,j),v in a.items():
       if i+j<=k0:poly[i,j,0,0,k0-i-j]+=v
       else:assert not v
      for (i,j),v in b.items():
       if i+j<=k0:poly[0,0,i,j,k0-i-j]-=v
       else:assert not v
      f.append({m:v%p for m,v in poly.items() if v%p})
    return f
@lru_cache(None)
def mono(n,d):
 if n==1:return((d,),)
 return tuple((i,)+m for i in range(d+1) for m in mono(n-1,d-i))
def affineblock(p,F,d):
    from numpy import zeros,uint16
    cols=mono(5,d);ind={m:j for j,m in enumerate(cols)};rows=[]
    for f in F:
     deg=sum(next(iter(f)))
     if deg>d:continue
     for a in mono(5,d-deg):
      s=[(ind[tuple(x+y for x,y in zip(m,a))],v%p) for m,v in f.items()]
      rows.append(s)
    m=zeros((len(rows),len(cols)),uint16)
    for i,s in enumerate(rows):
     for j,v in s:m[i,j]=v
    return m
def main():
 p=argparse.ArgumentParser();p.add_argument('--prime',type=int,default=113);p.add_argument('--N',type=int,default=6);p.add_argument('--degree',type=int,default=8);p.add_argument('--pair');p.add_argument('--rank-bin',default=os.path.join(os.path.dirname(__file__),'modrank'));a=p.parse_args()
 pairs=list(itertools.product((0,1),repeat=2)) if not a.pair else [tuple(map(int,a.pair))]
 print('modulus, sqrt2, square side',a.prime,params(a.prime),flush=True)
 for oa,ob in pairs:
  F=forms(a.prime,oa,ob,a.N);M=affineblock(a.prime,F,a.degree)
  r=subprocess.run([a.rank_bin,str(M.shape[0]),str(M.shape[1]),str(a.prime)],input=M.tobytes(),capture_output=True,check=True).stdout.decode().strip()
  print('pair',oa,ob,'moment cap',a.N,'degree',a.degree,'matrix',M.shape,'rank',r,flush=True)
if __name__=='__main__':main()

