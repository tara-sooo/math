#!/usr/bin/env python3
"""Exact two-dimensional configuration-space arrangement for the three finite-D4 exterior labels.
All coefficients lie in Z[a], a^4=4a²+4, isolated by 2<a<3.
No sample of rotations, no floating geometry, all dimensions of feasible translation sets allowed."""
from one_pentagon_rims import spans,search
import itertools,math,functools,collections,sys
from fractions import Fraction
K0=(0,0,0,0);K1=(1,0,0,0);KA=(0,1,0,0)
def K(n):return (n,0,0,0)
def add(x,y):return tuple(a+b for a,b in zip(x,y))
def neg(x):return tuple(-a for a in x)
def sub(x,y):return tuple(a-b for a,b in zip(x,y))
def scale(x,m):return tuple(a*m for a in x)
def mul(x,y):
 a,b,c,d=x;e,f,g,h=y
 j=b*h+c*g+d*f;k=c*h+d*g;l=d*h
 return (a*e+4*j+16*l,a*f+b*e+4*k,a*g+b*f+c*e+4*j+20*l,a*h+b*g+c*f+d*e+4*k)
def emb(p,lim):
 return p[0]*lim[0]+p[1]*lim[1]+p[2]*lim[2]+p[3]*lim[3]
def enclosure(bits):
 # floor(a 2^bits) by sign of its defining polynomial on [2,3].
 t=1<<bits;lo=2*t;hi=3*t
 while hi-lo>1:
  x=(hi+lo)//2
  if x**4-4*x*x*t*t-4*t**4<0:lo=x
  else:hi=x
 return t,(t**3,lo*t*t,lo*lo*t,lo**3),(t**3,hi*t*t,hi*hi*t,hi**3)
T0,L0,H0=enclosure(100)
def bounds(x,L,H):
 y=emb(x,L);q=[(h-l)*v for v,l,h in zip(x,L,H)]
 return y+sum(z for z in q if z<0),y+sum(z for z in q if z>0)
@functools.lru_cache(None)
def sign(x):
 if not any(x):return 0
 l,h=bounds(x,L0,H0);bs=100
 while l<=0<=h:
  bs*=2;t,L,H=enclosure(bs);l,h=bounds(x,L,H)
 return 1 if l>0 else -1
def pos(x,y):return (x,y)
def pneg(x):return (neg(x[0]),neg(x[1]))
def padd(x,y):return(add(x[0],y[0]),add(x[1],y[1]))
def psub(x,y):return(sub(x[0],y[0]),sub(x[1],y[1]))
def pscale(x,v):return(scale(x[0],v),scale(x[1],v))
def pc(x):return (x[0],neg(x[1]))
def pi(x):return (neg(x[1]),x[0])
def pmul(x,y):return(sub(mul(x[0],y[0]),mul(x[1],y[1])),add(mul(x[0],y[1]),mul(x[1],y[0])))
def pdet(x,y):return sub(mul(x[0],y[1]),mul(x[1],y[0]))
def side(x,y,z):return sign(pdet(psub(y,x),psub(z,x)))
def hull(v):
 def cmp(a,b):return sign(sub(a[0],b[0])) or sign(sub(a[1],b[1]))
 V=sorted(set(v),key=functools.cmp_to_key(cmp))
 def half(v):
  a=[]
  for p in v:
   while len(a)>=2 and side(a[-2],a[-1],p)<=0:a.pop()
   a.append(p)
  return a[:-1]
 return half(V)+half(V[::-1])
def line(x,y): # score≥0 left of x->y
 dx,dy=psub(y,x);return neg(dy),dx,pdet(x,y)
def lines(P):return [line(P[i-1],x) for i,x in enumerate(P)]
def cross(u,v):
 a,b,c=u;d,e,f=v
 return sub(mul(b,f),mul(c,e)),sub(mul(c,d),mul(a,f)),sub(mul(a,e),mul(b,d))
def dot(u,v):return add(add(mul(u[0],v[0]),mul(u[1],v[1])),mul(u[2],v[2]))
@functools.lru_cache(None)
def inverse(x):
 # Solve x*y=1 over Q in the coefficient basis (used only when canonicalizing a few hundred lines).
 B=[mul(x,tuple(int(i==j) for i in range(4))) for j in range(4)]
 A=[[Fraction(B[j][i]) for j in range(4)]+[Fraction(int(i==0))] for i in range(4)]
 for j in range(4):
  k=next(k for k in range(j,4) if A[k][j]);A[j],A[k]=A[k],A[j];f=A[j][j];A[j]=[v/f for v in A[j]]
  for k in range(4):
   if k!=j and A[k][j]:
    f=A[k][j];A[k]=[p-f*q for p,q in zip(A[k],A[j])]
 return tuple(row[4] for row in A)
def linekey(t):
 v=next(x for x in t[:2] if any(x));q=inverse(v);u=tuple(mul(l,q) for l in t);den=math.lcm(*(Fraction(c).denominator for x in u for c in x))
 return tuple(tuple(int(c*den) for c in x) for x in u),sign(v)
def marked(data):
 cuts,sw,P,cs,L,d=data;rows,row,site,nx,pv=spans(cuts)
 # All following coordinates are FOUR times physical.
 A=KA;two=K(2);h=sub(K(6),mul(A,A));Q=(h,mul(h,A));T=(two,scale(A,2));C=(scale(A,-2),scale(A,2));N=(scale(A,2),scale(A,2));SW=pneg(N);SE=(N[0],neg(N[1]));c0=(two,two);t=(sub(two,scale(A,2)),add(two,scale(A,2)))
 P0=[C,T,Q,pi(Q),pi(T)];P1=[psub(t,p) for p in P0];G,F=P1[2:4];mI=lambda v:pneg(pi(v))
 V=[N,T,Q,pi(Q),pi(T),SW,SE,mI(F),mI(G),P1[4],c0,P1[1],pi(F),pi(G),pneg(F),pneg(G)]
 lens={i:add(scale(A,int(v[0])),K(int(v[1]))) for (e,f,s),v in zip(P,L) for i in (e,f)}
 X=[None]*len(row)
 for j,rr in enumerate(rows):
  x=V[j];X[rr[0]]=x
  if len(rr)>1:
   k=rr[0];lr=scale(lens[k],2);dr={4:(K0,neg(lr)),5:(lr,K0),6:(K0,lr),10:(neg(lr),K0)}[j];X[rr[1]]=padd(x,dr)
 assert all(x is not None for x in X)
 S=hull([N,pi(N),pneg(N),mI(N)]);H=hull([g for q in (F,G) for g in (q,pi(q),pneg(q),mI(q))])
 return X,nx,S,H,hull(P0),hull(P1)
def poses(data,o,lab):
 X,nx,S,H,P,P1=marked(data);A=KA;h=sub(K(6),mul(A,A));mu=(mul(h,sub(K1,A)),mul(h,add(K1,A))) # 4*zeta*z
 u=(K(4),K0) if o<4 else mu
 j=o%4+(0 if o<4 else {2:0,8:2,10:1}[lab])
 for k in range(j%4):u=pi(u)
 f=lambda x:pmul(u,x if o<4 else pc(x))
 # below, all translations and points SIXTEEN times physical.
 Z=[f(x) for x in X];XX=[pscale(x,4) for x in X];H=[pscale(x,4) for x in H];P1=[pscale(x,4) for x in P1];AS=hull(list(map(f,S)));AP=hull(list(map(f,P)))
 # All halfplanes for the outer bound, and the convex OPEN obstacle for each source/target trace.
 allowed=[];hole=[];table=[];dic={}
 def idx(l):
  v,sig=linekey(l)
  if v not in dic:dic[v]=len(table);table.append(v)
  return dic[v],sig
 for i in range(len(X)):
  if i<10:
   outer=[lines([psub(v,z) for v in H]) for z in (Z[i],Z[nx[i]])]
   obs=lines(hull([psub(v,z) for v in P1 for z in (Z[i],Z[nx[i]])]))
  else:
   outer=[lines(hull([psub(z,v) for v in AS])) for z in (XX[i],XX[nx[i]])]
   obs=lines(hull([psub(z,v) for z in (XX[i],XX[nx[i]]) for v in AP]))
  allowed.append(list({idx(l) for b in outer for l in b}));hole.append(list({idx(l) for l in obs}))
 return XX,Z,nx,allowed,hole,table
# Approximate each algebraic number by an integer times 2^-30, proof of error ≤1 unit checked exactly.
GRID=1<<30
def quant(k):
 l,h=bounds(k,L0,H0);den=T0**3;z=(GRID*(h+l)+den)//(2*den)
 if l*GRID>=(z-1)*den and h*GRID<=(z+1)*den:return z
 # exceptionally tall coefficients: sharpen interval; an exact integer algebraic number is nevertheless allowed
 bits=200
 while True:
  t,L,H=enclosure(bits);l,h=bounds(k,L,H);den=t**3;z=(GRID*(l+h)+den)//(2*den)
  if l*GRID>=(z-1)*den and h*GRID<=(z+1)*den:return z
  bits*=2
def pack(t):
 q=tuple(quant(x) for x in t);return t,q,sum(abs(z) for z in q)
def val(P,L):
 _,(a,b,c),p=P;_,(d,e,f),l=L;t=a*d+b*e+c*f;err=p+l+3
 if t>err:return 1
 if t< -err:return -1
 return sign(dot(P[0],L[0]))
def addbasis(B,X):
 if len(B)>=3:return
 if not B:B.append(X);return
 if len(B)==1:
  l=cross(B[0],X)
  if any(any(p) for p in l):B.append(X)
 elif sign(dot(cross(B[0],B[1]),X)):B.append(X)
def combmask(x):
 return sum(1<<q for q,s in x if s>0),sum(1<<q for q,s in x if s<0)
def states(allowed,hole,table):
 abc=list(zip(map(combmask,allowed),map(combmask,hole)));tab=[pack(t) for t in table];out=collections.defaultdict(list)
 valid=0
 for j,u in enumerate(table):
  for v in table[:j]:
   P=cross(u,v);n=sign(P[2])
   if not n:continue
   if n<0:P=tuple(neg(q) for q in P)
   p=pack(P);pos=minus=0
   for c,l in enumerate(tab):
    s=val(p,l)
    if s>=0:pos|=1<<c
    if s<=0:minus|=1<<c
   mask=0
   for i,((ap,am),(bp,bm)) in enumerate(abc):
    if (ap&~pos) or (am&~minus):continue
    if not (bp&minus or bm&pos):continue # all facets strict interior to removed pentagon swept across segment
    mask|=1<<i
   addbasis(out[mask],P);valid+=1
 return out,valid
def ownercolors(data,cap):
 cuts,sw,P,C,L,d=data;rows,row,site,nx,pv=spans(cuts);ids=[i for i,r in enumerate(row) if (r<7)==(cap==0)];D={x:j for j,(gg,p,q) in enumerate(C) for x in gg};out=[]
 for w in itertools.product(range(3),repeat=len(ids)):
  if cap==0 and tuple(dict.fromkeys(w))!=tuple(range(len(set(w)))):continue
  ch=[i for k,i in enumerate(ids) if w[k]!=w[k-1]]
  if not 2<=len(ch)<=4 or len({D[c] for c in ch})!=len(ch) or any(C[D[c]][1]==0 for c in ch):continue
  M=tuple(sum(1<<i for j,i in enumerate(ids) if w[j]==k) for k in range(3))
  rs={D[c]:c for c in ch};blocked=0
  for j,(gg,p,q) in enumerate(C):
   flat=next((u for u in gg if site[u] is None),None)
   if flat is not None and flat not in ch and j in rs and site[rs[j]] not in {2,3,10}:blocked|=1<<j
  out.append((M,blocked))
 return out
def maskbases(ms,needed):
 out={0:[None,None,None]} # owner wholly internal both sides -> no exterior constraint, admissible
 for m in needed:
  if not m:continue
  b=[]
  for e,V in ms.items():
   if m&~e:continue
   for p in V:addbasis(b,p)
   if len(b)==3:break
  out[m]=b
 return out
def direct(data,XX,Z,nx,M,t):
 P=data[2];C=data[3];D={x:j for j,(g,p,q) in enumerate(C) for x in g};par={i:(j,s) for k,l,s in P for i,j in ((k,l),(l,k))}
 # Both source image and target segments live in target coordinates. Enforce intersections if either segment is owned.
 def between(a,b,c):
  if side(a,b,c):return False
  dx,dy=psub(c,a);x,y=psub(c,b);return sign(add(mul(dx,x),mul(dy,y)))<=0
 for i in range(10):
  x,y=padd(Z[i],t),padd(Z[nx[i]],t)
  for j in range(10,20):
   if not (M&(1<<i) or M&(1<<j)):continue
   v,w=XX[j],XX[nx[j]]
   if side(x,y,v)*side(x,y,w)<0 and side(v,w,x)*side(v,w,y)<0:return False
   pts={z for z in (x,y,v,w) if between(x,y,z) and between(v,w,z)}
   if not pts:continue
   if len(pts)>1:
    k,s=par[i]
    if k!=j or not M&(1<<i) or not M&(1<<j) or x!=(w if s else v) or y!=(v if s else w):return False
   else:
    z=next(iter(pts));u=i if z==x else nx[i] if z==y else None;v0=j if z==v else nx[j] if z==w else None
    if u is None or v0 is None or D[u]!=D[v0]:return False
 return True
def group_full(o):
 ts=[(j%4,1 if j<4 else -1) for j in o]
 def mul(g,h):k,d=g;l,e=h;return (k+d*l)%4,e*d
 k,d=ts[0];iv=(-k*d%4,d);gg=[mul(iv,t) for t in ts[1:]];seen={(0,1)};q=[(0,1)]
 for g in q:
  for h in gg:
   v=mul(h,g)
   if v not in seen:seen.add(v);q.append(v)
 return len(seen)==8
def one(data,lab,common):
 D,E=ownercolors(data,0),ownercolors(data,1);pairs=[(M,N) for M,b in D for N,c in E if not b&c];needed={m|n for M,N in pairs for m,n in zip(M,N)}
 base={m:[] for m in needed};sync={m:[] for m in needed};stats=[]
 for o in range(8):
  rel=o%4 if o<4 else 4+(o-4+{2:0,8:2,10:1}[lab])%4
  XX,Z,nx,A,H,tab=poses(data,o,lab)
  if rel not in common:common[rel]=states(A,H,tab),tab
  (ms,n0),T=common[rel];assert T==tab
  B=maskbases(ms,needed);tabp=[pack(t) for t in tab];abc=list(zip(map(combmask,A),map(combmask,H)))
  mark={x:i for i,(u,p,q) in enumerate(data[3]) for x in u};at=[]
  for i in range(10):
   for j in range(10,20):
    if mark[i]!=mark[j]:continue
    t=psub(XX[j],Z[i]);p=pack((*t,K1));pos=minus=0
    for v,d in enumerate(tabp):
     s=val(p,d)
     if s>=0:pos|=1<<v
     if s<=0:minus|=1<<v
    mask=sum(1<<i for i,((ap,am),(bp,bm)) in enumerate(abc) if not (ap&~pos or am&~minus) and (bp&minus or bm&pos))
    if t not in [u[0] for u in at]:at.append((t,mask))
  for m in needed:
   if not B[m]:continue
   base[m].append(o)
   if len(B[m])==3 or any(not(m&~mask) and direct(data,XX,Z,nx,m,t) for t,mask in at):sync[m].append(o)
  stats.append((len(tab),n0,len(ms)))
 def count(dd):
  good=po=0
  for M,N in pairs:
   vv=[dd[m|n] for m,n in zip(M,N)]
   if all(vv):
    good+=1;po+=sum(group_full(o) for o in itertools.product(*vv))
  return good,po
 return len(pairs),stats,count(base),count(sync)
if __name__=='__main__':
 import argparse,json
 p=argparse.ArgumentParser();p.add_argument('--labels');args=p.parse_args()
 if args.labels:data=[json.loads(l) for l in open(args.labels)]
 else:
  data=[];search(4,data.append)
 cache={}
 for lab in (2,8,10):
  print('label',lab,one(data[lab-1],lab,cache),flush=True)
