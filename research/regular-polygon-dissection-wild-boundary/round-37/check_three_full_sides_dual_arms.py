"""Exact (integer-checked) three-full-side posture verifier. scipy proposes, integer intervals certify."""
import argparse,itertools,math,time,sys
import numpy as np
from scipy.optimize import linprog
D=10000000; T=1000000
class I:
 __slots__=('a','b')
 def __init__(s,a,b=None):s.a=int(a);s.b=s.a if b is None else int(b)
 def __add__(s,o):return I(s.a+o.a,s.b+o.b)
 def __neg__(s):return I(-s.b,-s.a)
 def __sub__(s,o):return s+-o
 def __mul__(s,o):
  vals=(s.a*o.a,s.a*o.b,s.b*o.a,s.b*o.b)
  return I(min(vals)//D,-((-max(vals))//D))
 def __repr__(s):return f'I({s.a},{s.b})'
def rat(a,b=1):return I(a*D//b,-((-a*D)//b))
U=rat(1);Z=rat(0);neg=-U;half=rat(1,2)
rt=I(17320508,17320509);H=I(13160740,13160741);r=I(7598356,7598357)
assert rt.a**2<3*D**2<rt.b**2 and H.a**4<3*D**4<H.b**4 and 3*r.a**4<D**4<3*r.b**4
W=((Z,neg),(rt*half,half),(-rt*half,half));S=((Z,H),(-r,Z),(r,Z));NQ=((Z,U),(U,Z),(neg,Z));Dq=(Z,Z,U);Q=((Z,Z),(U,Z),(U,U),(Z,U)); sides=((0,1),(0,3),(1,2))
def angle(ab):
 a,b=ab
 if a==b and abs(a)==2*T:return -half,rt*rat(1 if a>0 else -1,2)
 assert -T<a<=b<T
 m=0 if a*b<=0 else min(abs(a),abs(b));M=max(abs(a),abs(b))
 return I(rat(T*T-M*M,T*T+M*M).a,rat(T*T-m*m,T*T+m*m).b),I(rat(2*a*T,T*T+a*a).a,rat(2*b*T,T*T+b*b).b)
def matrix(i,ab,e):
 c,s=angle(ab);p,q=(-NQ[i][0],-NQ[i][1]);b0,b1=W[i];u=p*c-q*s;v=p*s+q*c
 if e==1:return ((u*b0+v*b1,u*b1-v*b0),(v*b0-u*b1,v*b1+u*b0))
 return ((u*b0-v*b1,u*b1+v*b0),(v*b0+u*b1,v*b1-u*b0))
def ac(x):return {0:x}
def av(k):return {k:U}
def plus(a,b):
 c=a.copy()
 for k,v in b.items():c[k]=c[k]+v if k in c else v
 return c
def times(k,a):return {j:k*v for j,v in a.items()}
def negA(a):return {k:-v for k,v in a.items()}
def sub(a,b):return plus(a,negA(b))
def addp(a,b):return tuple(plus(u,v) for u,v in zip(a,b))
def subp(a,b):return tuple(sub(u,v) for u,v in zip(a,b))
def dot(a,b):return plus(times(a[0],b[0]),times(a[1],b[1]))
def step(M,p):return tuple(dot(u,p) for u in M)
def cv(p):return tuple(ac(x) for x in p)
def ip(p,q,k):return tuple(plus(ac(a),times(b-a,av(k))) for a,b in zip(p,q))
def row(a,n):
 v=[a.get(k,Z).a for k in range(1,n+1)];return (v,-a.get(0,Z).a)
def negif(h,t):return h if t==1 else negA(h)
def geometry(B,E,custom):
 # custom=-1: no crossings. Otherwise permit one specified pair from pairs in order.
 M=[matrix(i,v,e) for i,(v,e) in enumerate(zip(B,E))];MT=[list(zip(*m)) for m in M];N=14 if custom==-1 else 16
 Y=[(av(i*2+1),av(i*2+2)) for i in range(3)];P=[cv(s) for s in S]
 def f(i,x):return addp(Y[i],step(M[i],subp(x,P[i])))
 def g(i,x):return addp(P[i],step(MT[i],subp(x,Y[i])))
 def inS(x):return [sub(dot(w,x),ac(k)) for w,k in zip(W,(Z,H*half,H*half))]
 def inQ(x):return [negA(x[0]),sub(x[0],ac(U)),negA(x[1]),sub(x[1],ac(U))]
 def hb(i,x):return plus(ac(Dq[i]),dot(NQ[i],f(i,x)))
 base=[];bars=[[g(i,cv(Q[k])) for k in s] for i,s in enumerate(sides)]
 for pts in bars:
  for x in pts:base+=inS(x)
 si={};norm={};hand={}
 pairs=((0,1),(0,2),(1,2))
 for l,(i,j) in enumerate(pairs):
  x=ip(S[i],S[j],7+l)
  for i,j in ((i,j),(j,i)):
   y=f(i,x);base+=inQ(y);si[i,j]=(Y[i],y)
   k=3-i-j;ax=tuple(-x for x in W[k]);norm[i,j]=tuple(plus(ac(w[0]*ax[0]),ac(w[1]*ax[1]))[0] for w in M[i]);hand[i,j]=E[i]*(1 if j==(i+1)%3 else -1)
 top=(av(10),ac(U));base+=inS(g(1,top))+inS(g(2,top))
 ps=(plus(times(rat(2)*r,av(11)),ac(-r)),times(H,av(12)));pt=(av(13),av(14))
 base+=inS(ps)
 for i in range(3):base+=inQ(f(i,ps))+inS(g(i,pt))
 groups=[]
 def alternatives(a,b,c,d):
  return [[negif(u,k) for u in l] for l,k in (((a,b),1),((a,b),-1),((c,d),1),((c,d),-1))]
 for A,Bb in itertools.combinations(si,2):
  i,j=A[0],Bb[0]
  if i==j:continue
  z=[dot(norm[C],subp(x,Y[C[0]])) for C,F in ((A,Bb),(Bb,A)) for x in si[F]]
  ops=alternatives(*z)
  if hand[A]!=hand[Bb]:ops.append([z[0],z[2]]) # both roots outside/at opposing inward supports
  groups.append(ops)
 for num,(i,j) in enumerate(pairs):
  z=[hb(k,x) for k,l in ((i,j),(j,i)) for x in bars[l]];ops=alternatives(*z)
  if num==custom:
   ti=ip(Q[sides[i][0]],Q[sides[i][1]],15);tj=ip(Q[sides[j][0]],Q[sides[j][1]],16);xi,xj=g(i,ti),g(j,tj);d=subp(xi,xj)
   for ei,ej in itertools.product(range(1 if i else 2),range(1 if j else 2)):
    # index 0 = lower endpoint for vertical bars, index 0 or 1 is allowed on bottom.
    part=[d[0],negA(d[0]),d[1],negA(d[1]),negA(z[ej]),z[1-ej],negA(z[2+ei]),z[3-ei]]
    part+=inQ(f(i,bars[j][ej]))+inQ(f(j,bars[i][ei]))
    owni=0 if i else (1 if ei==0 else 2);ownj=0 if j else (1 if ej==0 else 2)
    part+=inS(g(owni,ti))+inS(g(ownj,tj))
    ops.append(part)
  groups.append(ops)
 def conv(a):
  a=[row(v,N) for v in a];return np.array([v[0] for v in a],dtype=np.int64),np.array([v[1] for v in a],dtype=np.int64)
 return conv(base),[[conv(a) for a in group] for group in groups]
def oracle(base,groups,budget=300):
 A,b=base;indices=set(range(len(groups)));nodes=0
 def rec(A,b,left):
  nonlocal nodes
  nodes+=1
  if nodes>budget:return False
  m,N=A.shape;aug=np.column_stack([A/D,-np.ones(m)])
  sol=linprog([0]*N+[1],A_ub=aug,b_ub=b/D,bounds=[(0,1)]*N+[(None,None)],method='highs')
  if not sol.success:raise RuntimeError(sol.message)
  if sol.fun>1e-10:
   # SciPy is NOT the proof authority.  Verify a nonnegative integer combination
   # lower-bounded on the whole unit box. Object/int use unbounded exact products.
   y=np.array([max(0,int(round(-v*10**8))) for v in sol.ineqlin.marginals],dtype=object)
   ab=y@A.astype(object); bound=sum(min(0,int(u)) for u in ab)-int(y@b.astype(object))
   if bound>0:return True
  x=sol.x[:N];best=0.0;pick=None
  for i in left:
   err=min(max((q@x-v)/D) for q,v in groups[i])
   if err>best+1e-10:best=err;pick=i
  if pick is None:return False
  for q,v in groups[pick]:
   if not rec(np.vstack((A,q)),np.r_[b,v],left-{pick}):return False
  return True
 return rec(A,b,indices),nodes

def global_walk(Broot,E,mode,terminal=300,cap=100000,obudget=256,verbose=0):
 count=proof=nlp=dep=0;un=[];start=time.time()
 def rec(B,d):
  nonlocal count,proof,nlp,dep
  count+=1;dep=max(dep,d)
  if count>cap:return False
  ok,n=oracle(*geometry(B,E,mode),budget=obudget);nlp+=n
  if verbose and count%verbose==0:print('progress',count,proof,nlp,dep,round(time.time()-start,2),flush=True)
  if ok:proof+=1;return True
  ws=[v-u for u,v in B];k=int(np.argmax(ws));u,v=B[k]
  if v-u<=terminal:un.append(B);return False
  m=(u+v)//2;L=B.copy();R=B.copy();L[k]=(u,m);R[k]=(m,v)
  return rec(L,d+1) and rec(R,d+1)
 outcome=rec(list(Broot),0);return outcome,(count,proof,nlp,dep),un[:1]

def main():
 p=argparse.ArgumentParser(description=__doc__);p.add_argument('kind',choices=['free-third','box','all']);p.add_argument('--sign',type=int,default=-1,help='bit i negative; -1 means all 8');p.add_argument('--mode',type=int,default=-2,help='-2 all 3 allowed pairs; -1 zero crossings; 0,1,2 allow pairs 01,02,12');p.add_argument('--range',type=int,nargs=6);p.add_argument('--cap',type=int,default=100000);p.add_argument('--terminal',type=int,default=500);p.add_argument('--obudget',type=int,default=200);p.add_argument('--coarse',type=int,nargs=2,help='one binary angular box at specified depth and index');args=p.parse_args()
 assert -1<=args.sign<8 and -2<=args.mode<3 and args.cap>0 and args.terminal>0 and args.obudget>0
 ordinary=(-268000,268000);special=[(-2*T,-2*T),(2*T,2*T)]
 if args.kind=='free-third':roots=[[(-123170,-120170),(120170,123170),v] for v in [ordinary]+special]
 elif args.kind=='box':
  if args.range is None:p.error('--range l0 u0 l1 u1 l2 u2 is required')
  roots=[list(zip(args.range[::2],args.range[1::2]))]
 else:roots=[list(v) for v in itertools.product([ordinary]+special,repeat=3)]
 if args.coarse:
  depth,index=args.coarse;assert depth>=0 and 0<=index<2**depth
  for B in roots:
   for stepn in range(depth):
    w=[b-a for a,b in B];k=int(np.argmax(w));a,b=B[k];m=(a+b)//2
    B[k]=(m,b) if index>>(depth-1-stepn)&1 else (a,m)
 bad=0
 for g in (range(8) if args.sign<0 else [args.sign]):
  E=tuple(-1 if g>>i&1 else 1 for i in range(3))
  for m in ((0,1,2) if args.mode==-2 else [args.mode]):
   totals=[0,0,0,0];un=[]
   for B in roots:
    ok,st,u=global_walk(B,E,m,terminal=args.terminal,cap=args.cap,obudget=args.obudget)
    totals=[totals[k]+st[k] if k<3 else max(totals[k],st[k]) for k in range(4)]
    if not ok:un.append((B,u))
   bad+=len(un);print(g,m,*totals,len(un),flush=True)
   if un:print('unresolved',un[0],flush=True)
 return 1 if bad else 0
if __name__=='__main__':sys.exit(main())
