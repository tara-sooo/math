#!/usr/bin/env python3
"""Generate mod-p raw polygon vertex/moment data for two-residue folded-line tests."""
from two_residual_moments import *
from collections import Counter
def exact_geom4(oa,ob):
 """4* each coordinate in the basis 1,a,a^2,a^3 of Q(a)."""
 def v(a=0,b=0,c=0,d=0):return(a,b,c,d)
 def vn(x):return tuple(-t for t in x)
 def sub(x,y):return tuple(t-s for t,s in zip(x,y))
 def rot(z):return(vn(z[1]),z[0])
 def neg(z):return(vn(z[0]),vn(z[1]))
 def rpts(P,k):
  for _ in range(k):P=list(map(rot,P))
  return P
 q=(v(6,0,-1),v(0,6,0,-1));C=(v(0,-2),v(0,2));T=(v(2),v(0,2))
 Q=[q,rot(q),neg(q),neg(rot(q))];P=[C,T,q,rot(q),rot(T)][::-1]
 tr=(v(2,-2),v(2,2));Y=[(sub(tr[0],x),sub(tr[1],y)) for x,y in P]
 q0=(v(2),v(2));Q0=[q0,rot(q0),neg(q0),neg(rot(q0))]
 return [Q,P,rpts(P,1+oa)],[Q0,Y,rpts(Y,1+ob)]
def check_vertices(p,oa,ob):
 s,a=params(p);four=pow(4,-1,p)
 def red(c):return four*sum(x*pow(a,j,p) for j,x in enumerate(c))%p
 for E,G,ex in zip(exact_geom4(oa,ob),geom(p,oa,ob),[(9+oa,5+oa),(11+ob,8+2*ob)]):
  ec=Counter(v for P in E for v in P);gc=Counter(v for P in G for v in P)
  assert (len(ec),sum(n==1 for n in ec.values()))==ex
  rm={(red(x),red(y)):k for (x,y),k in ec.items()}
  assert len(rm)==len(ec) and rm==gc
def main(p,oa,ob,K):
 check_vertices(p,oa,ob)
 G,H=geom(p,oa,ob)
 print(p,K)
 for X in (G,H):
  W=Counter(v for piece in X for v in piece)
  I=integrals(p,X,K)
  print(len(W))
  for (x,y),k in W.items():print(x,y,int(k==1))
  for l in range(K+1):
   print(*[I[i,l-i] for i in range(l+1)])
if __name__=='__main__':main(*map(int,sys.argv[1:]))

