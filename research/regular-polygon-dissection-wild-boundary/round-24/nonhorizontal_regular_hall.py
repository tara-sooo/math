#!/usr/bin/env python3
"""Exact finite physical-window Hall tests for algebraic nonhorizontal hexagon--square positions."""
from dataclasses import dataclass
from fractions import Fraction as F
from functools import total_ordering
from itertools import combinations

@total_ordering
@dataclass(frozen=True)
class Q3:
    a: F = F(0)
    b: F = F(0)
    def __post_init__(self):
        object.__setattr__(self,"a",F(self.a))
        object.__setattr__(self,"b",F(self.b))
    def __add__(self,y):
        return Q3(self.a+y.a,self.b+y.b)
    def __neg__(self):
        return Q3(-self.a,-self.b)
    def __sub__(self,y):
        return self+-y
    def __mul__(self,y):
        return Q3(self.a*y.a+3*self.b*y.b,self.a*y.b+self.b*y.a)
    def __truediv__(self,y):
        n=y.a*y.a-3*y.b*y.b
        assert n
        return self*Q3(y.a/n,-y.b/n)
    def s(self):
        a,b=self.a,self.b
        if a==0: return (b>0)-(b<0)
        if b==0: return (a>0)-(a<0)
        if a>0 and b>0: return 1
        if a<0 and b<0: return -1
        n=a*a-3*b*b
        return ((n>0)-(n<0))*(1 if a>0 else -1)
    def __lt__(self,y):
        return (self-y).s()<0

D=Q3(-1,2)     # u^2=2 sqrt(3)-1 in normalized vertical-period units.
ZERO3=Q3()
ONE3=Q3(1)

def coerce(x):
    return x if isinstance(x,K) else K(Q3(x))

@total_ordering
@dataclass(frozen=True)
class K:
    c: Q3=ZERO3
    d: Q3=ZERO3
    def __add__(self,y):
        y=coerce(y)
        return K(self.c+y.c,self.d+y.d)
    __radd__=__add__
    def __neg__(self):
        return K(-self.c,-self.d)
    def __sub__(self,y):
        return self+-coerce(y)
    def __rsub__(self,y):
        return coerce(y)+-self
    def __mul__(self,y):
        y=coerce(y)
        return K(self.c*y.c+self.d*y.d*D,self.c*y.d+self.d*y.c)
    __rmul__=__mul__
    def __truediv__(self,y):
        y=coerce(y)
        n=y.c*y.c-y.d*y.d*D
        return self*K(y.c/n,-y.d/n)
    def s(self):
        sc,sd=self.c.s(),self.d.s()
        if not sc: return sd
        if not sd or sc==sd: return sc
        return (self.c*self.c-self.d*self.d*D).s()*sc
    def __lt__(self,y):
        return (self-y).s()<0
    def floor(self):
        if self.s()<0:
            return -(-self).floor()-int((-self)!=coerce((-self).floor()))
        lo,hi=0,1
        while coerce(hi)<=self: lo,hi=hi,2*hi
        while hi-lo>1:
            k=(hi+lo)//2
            if coerce(k)<=self: lo=k
            else: hi=k
        return lo
    def mod(self,p):
        return self-(self/p).floor()*p

from collections import deque
import sys
sys.setrecursionlimit(20000)

Z=coerce(0)
ROOT3=K(Q3(0,1))
U=K(ZERO3,ONE3)

class Dinic:
    def __init__(self,n):
        self.g=[[] for _ in range(n)]
    def edge(self,u,v,w):
        p=[v,w,len(self.g[v])]
        q=[u,0,len(self.g[u])]
        self.g[u].append(p);self.g[v].append(q)
    def flow(self,s,t):
        amount=0
        while True:
            h=[-1]*len(self.g);h[s]=0;qu=deque([s])
            while qu:
                x=qu.popleft()
                for y,c,_ in self.g[x]:
                    if c and h[y]<0: h[y]=h[x]+1;qu.append(y)
            if h[t]<0:return amount
            it=[0]*len(self.g)
            def dfs(x,m):
                if x==t:return m
                while it[x]<len(self.g[x]):
                    e=self.g[x][it[x]]
                    y,c,j=e
                    if c and h[y]==h[x]+1:
                        d=dfs(y,min(m,c))
                        if d:
                            e[1]-=d
                            self.g[y][j][1]+=d
                            return d
                    it[x]+=1
                return 0
            while True:
                f=dfs(s,10**9)
                if not f:break
                amount+=f

def required_matching(sources,targets,edges,mandatory_s,mandatory_t):
    si={x:i for i,x in enumerate(sources)}
    ti={x:len(si)+i for i,x in enumerate(targets)}
    sp,tq,ss,tt=len(si)+len(ti),len(si)+len(ti)+1,len(si)+len(ti)+2,len(si)+len(ti)+3
    n=tt+1;g=Dinic(n);b=[0]*n;arcs=[]
    def add(u,v,capacity):
        g.edge(u,v,capacity);arcs.append((u,v,capacity))
    def bound(u,v,lo,hi):
        add(u,v,hi-lo);b[u]-=lo;b[v]+=lo
    for x,i in si.items():bound(sp,i,int(x in mandatory_s),1)
    for x,i in ti.items():bound(i,tq,int(x in mandatory_t),1)
    for x,y in edges:bound(si[x],ti[y],0,1)
    bound(tq,sp,0,len(si)+len(ti)+1)
    req=0
    for i,w in enumerate(b):
        if w>0:add(ss,i,w);req+=w
        elif w<0:add(i,tt,-w)
    f=g.flow(ss,tt)
    reach={ss};agenda=[ss]
    while agenda:
        u=agenda.pop()
        for v,capacity,_ in g.g[u]:
            if capacity and v not in reach:reach.add(v);agenda.append(v)
    cut=sum(cap for u,v,cap in arcs if u in reach and v not in reach)
    assert tt not in reach and cut==f
    return f==req,req-f,req,cut

class Candidate:
    def __init__(self,J,Y,k,a_multiple,P_g,R_h,s_x,s_y,t_x,t_y):
        global D
        denom=J*J+3*Y*Y
        self.area=ROOT3*F(denom,6)
        D=Q3(-k*k,F(denom,6))   # U^2=A'-k^2.
        assert D>Q3()
        self.k=k
        self.a=a_multiple*ROOT3
        self.b=(U-P_g*self.a)/(2*R_h)
        self.L=2*self.a
        assert (P_g-k)%2==0 and self.a>Z and self.b!=Z
        self.t_x=coerce(t_x);self.t_y=coerce(t_y)
        self.v=[]
        x=ROOT3*F(Y,3);y=coerce(F(J,3))
        for j in range(6):
            self.v.append((x+coerce(s_x),y+coerce(s_y)))
            x,y=(x-ROOT3*y)/2,(ROOT3*x+y)/2
        # Check explicitly that all three apothem normal translations lie
        # in the ACTUAL translation lattice: (P a + 2R b, integer n),
        # P ≡ n mod 2. These are deliberately taken with R=0 here.
        for j in range(3):
            x,y=(self.v[j][0]+self.v[j+1][0]-2*coerce(s_x),
                 self.v[j][1]+self.v[j+1][1]-2*coerce(s_y))
            p=x/self.a
            assert p==coerce(p.floor()) and y==coerce(y.floor())
            assert (p.floor()-y.floor())%2==0
        assert P_g*self.a+2*R_h*self.b==U
        self.ss=max(abs_k(x) for x,y in self.v)
        self.sy=max(abs_k(y) for x,y in self.v)
        self.ts=abs_k(self.t_x)+(U+k)/2
        self.ty=abs_k(self.t_y)+(U+k)/2
    def section(self,y,target):
        if target:
            z=y-self.t_y;k=self.k
            x=max((-self.area/2-k*z)/U,(-self.area/2+U*z)/k)+self.t_x
            X=min((self.area/2-k*z)/U,(self.area/2+U*z)/k)+self.t_x
            if x==X:raise ValueError("target extreme vertex slice")
            return (x,X) if x<X else None
        ans=[]
        for i,(x,z) in enumerate(self.v):
            X,Z1=self.v[(i+1)%6]
            if y==z or y==Z1:raise ValueError("source vertex slice")
            if min(z,Z1)<y<max(z,Z1):
                ans.append(x+(X-x)*(y-z)/(Z1-z))
        return (min(ans),max(ans)) if ans else None
    def layer(self,r,t):
        if r==Z:raise ValueError("quotient chart cut")
        result=[]
        for side,bx,by in [(False,self.ss,self.sy),(True,self.ts,self.ty)]:
            sites=set()
            for j in range(-(by+abs_k(t)).floor()-1,(by+abs_k(t)).floor()+2):
                sec=self.section(t+j,side)
                if sec is None:continue
                lo,hi=sec
                mlow,mhigh=(lo-r)/self.a,(hi-r)/self.a
                if mlow==coerce(mlow.floor()) or mhigh==coerce(mhigh.floor()):
                    raise ValueError("point at host boundary")
                for m in range(mlow.floor()+1,mhigh.floor()+1):
                    if (m-j)%2==0:sites.add(((m+j)//2,(m-j)//2))
            result.append(sites)
        return result
    def check(self,r,t,count):
        r=r.mod(self.L)
        rr={-1:(r-self.b).mod(self.L),0:r}
        for i in range(1,count+1):rr[i]=(rr[i-1]+self.b).mod(self.L)
        layers=[(i,*self.layer(rr[i],t if i%2==0 else -t)) for i in range(-1,count+1)]
        S={i:s for i,s,t1 in layers};T={i:t1 for i,s,t1 in layers}
        mandatory_s={(n,p,q) for n in range(count) for p,q in S[n]}
        mandatory_t={(n,p,q) for n in range(count) for p,q in T[n]}
        sources=set(mandatory_s);targets=set(mandatory_t);edges=[]
        for n in range(-1,count):
            k=((rr[n]+self.b)/self.L).floor()
            for p,q in S[n]:
                src=(n,p,q)
                if n>=0:
                    for j in [0,1]:
                        if (p+j,q) in T[n]:edges.append((src,(n,p+j,q)))
                if (q+k,p+k) in T[n+1]:
                    dst=(n+1,q+k,p+k)
                    sources.add(src);targets.add(dst);edges.append((src,dst))
        good,deficit,required,cut=required_matching(sorted(sources),sorted(targets),edges,mandatory_s,mandatory_t)
        return (good,deficit,required,cut,[len(S[n]) for n in range(count)], [len(T[n]) for n in range(count)],
                len(mandatory_s-{x for x,y in edges}),len(mandatory_t-{y for x,y in edges}))

def abs_k(x):
    return -x if x<Z else x

def word_ball_check(candidate,x0,y0,depth):
    def g(v):
        m,n,j=v;return m+1,n,j+1
    def ginv(v):
        m,n,j=v;return m-1,n,j-1
    def h(v):
        m,n,j=v;return m,n+1,-j
    def hinv(v):
        m,n,j=v;return m,n-1,-j
    def identity(v):return v
    def inside(v,target):
        m,n,j=v
        x=x0+m*candidate.a+n*candidate.b
        y=(-1 if n%2 else 1)*y0+j
        sec=candidate.section(y,target)
        if sec is None:return False
        lo,hi=sec
        if x==lo or x==hi:raise ValueError("actual finite Hall test uses a boundary point")
        return lo<x<hi
    ball={(0,0,0)}
    for k in range(depth):
        ball|={f(v) for f in [g,ginv,h,hinv] for v in ball}
    s={v for v in ball if inside(v,False)}
    t={v for v in ball if inside(v,True)}
    Sf=[identity,g,h];Tinv=[identity,ginv,hinv]
    neighbors_s={v:{f(v) for f in Sf if inside(f(v),True)} for v in s}
    neighbors_t={v:{f(v) for f in Tinv if inside(f(v),False)} for v in t}
    assert all(neighbors_s.values()) and all(neighbors_t.values())
    W={(0,0,0),(0,-1,0),(1,-1,-1)}
    assert W<=s
    N=set().union(*(neighbors_s[v] for v in W))
    assert N=={(0,0,0),(1,0,1)} and len(N)<len(W)
    return len(ball),len(s),len(t),[(v,sorted(neighbors_s[v])) for v in sorted(W)]

def strict_slack_certificate(candidate,x0,y0,frames):
    hex_slacks=[];square_slacks=[]
    for m,n,j in frames:
        x=x0+m*candidate.a+n*candidate.b
        y=(-1 if n%2 else 1)*y0+j
        for i,(p,q) in enumerate(candidate.v):
            u,v=candidate.v[(i+1)%6]
            hex_slacks.append(abs_k((u-p)*(y-q)-(v-q)*(x-p)))
        xx=x-candidate.t_x;yy=y-candidate.t_y
        for w in [U*xx+candidate.k*yy,-candidate.k*xx+U*yy]:
            square_slacks.extend([abs_k(candidate.area/2-w),abs_k(candidate.area/2+w)])
    return min(hex_slacks),min(square_slacks)

if __name__=="__main__":
    # Equal areas, generic hex phase, all four exact lattice-vector checks.
    # These are particular poses, not a claim of feasibility of other
    # necessary tests and not a pruning of all poses of this geometry.
    candidate=Candidate(72,16,20,2,0,1,0,F(1,3),F(1,4),F(-2,5))
    samples=[(F(1,7),F(1,11)),(F(2,7),F(1,8)),(F(3,7),F(2,13)),
             (F(4,7),F(1,9)),(F(5,7),F(3,13))]
    found=0
    for r,t in samples:
        try:
            v=candidate.check(coerce(r),coerce(t),2)
        except ValueError:continue
        print(r,t,v)
        found+=not v[0]
    assert found>0

    strict=Candidate(72,16,33,2,-35,33,0,F(-29,4),5,-11)
    # An actual square-line shear: m=-32, r=16, vertical 16.
    lam_x=-32*strict.a+32*strict.b
    assert 16*U-33*lam_x==strict.area
    print("Actual depth-2 word-ball Hall witness:",
          word_ball_check(strict,coerce(F(-107,8)),coerce(F(-83,8)),2))

    frames={(0,0,0)}
    for _ in range(3):
        frames|={w for m,n,j in frames for w in
                 [(m+1,n,j+1),(m-1,n,j-1),(m,n+1,-j),(m,n-1,-j)]}
    x0,y0=coerce(F(-107,8)),coerce(F(-83,8))
    slack=strict_slack_certificate(strict,x0,y0,frames)
    assert all(coerce(1)<q for q in slack)
    assert coerce(26*26)>coerce(F(5952,9))  # hex side <26
    assert U<coerce(33)                   # both square dot coefficients ≤33
    print("All radius-3 absolute host half-plane slacks strictly exceed 1:",len(frames))

    # Two full lattice-lift layers of the same orbit. h^{-1} of the root
    # has y=83/8; subtract ten copies of (a,1) to get the phase 3/8.
    r=(x0-strict.b-10*strict.a).mod(strict.L)
    full=strict.check(r,coerce(F(3,8)),2)
    assert tuple(full[:4])==(False,68,993,925)
    print("Full two-layer finite Hall on the strictness datum:",full)
