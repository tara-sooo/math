#!/usr/bin/env python3
"""Exact lifted automaton regression on the archived horizontal-sided hexagon--square datum."""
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

Z=coerce(0)
A=K(Q3(0,1))
U=K(ZERO3,ONE3)
B=(U-A)/2
P=2*A

def powset(s):
    s=tuple(sorted(s))
    for j in range(len(s)+1):
        for t in combinations(s,j):
            yield frozenset(t)

def width_interval(y, target, center_x, center_y):
    if not target:
        if not -coerce(1)<y<coerce(1):
            return None
        abs_y=-y if y<Z else y
        radius=(2-abs_y)/A
        return (-radius,radius)
    v=y-center_y
    low=max((-A-v)/U,-A+U*v)+center_x
    high=min((A-v)/U,A+U*v)+center_x
    return (low,high) if low<high else None

def slot_intervals(y,center_x,center_y):
    # For the supplied regression centers below, |x|<3, |y|<3 for
    # both hosts in d units, and residue r lies in [0,2sqrt(3)).
    # If x=r+(p+q)sqrt(3), y=(p-q)+y_base, then |p|,|q|<=8 suffices.
    pairs={}
    for target in [False,True]:
        table={}
        for p in range(-8,9):
            for q in range(-8,9):
                sec=width_interval(y+p-q,target,center_x,center_y)
                if sec is not None:
                    low=max(Z,sec[0]-(p+q)*A)
                    high=min(P,sec[1]-(p+q)*A)
                    if low<high: table[p,q]=(low,high)
        pairs[target]=table
    return pairs[False],pairs[True]

def at(tables,r):
    return tuple({n for n,(lo,hi) in table.items() if lo<r<hi}
                 for table in tables)

def direct_ok(s,t):
    if len(s)!=len(t): return False
    for q in {q for p,q in s|t}:
        aa=sorted(p for p,j in s if j==q)
        bb=sorted(p for p,j in t if j==q)
        if len(aa)!=len(bb) or any(v-u not in (0,1) for u,v in zip(aa,bb)):
            return False
    return True

def glide(source,k):
    return (source[1]+k,source[0]+k)

def transition(s,t,next_t,lattice_correction):
    eligible={x for x in s if glide(x,lattice_correction) in next_t}
    out=set()
    for inc in powset(t):
        for go in powset(eligible):
            if direct_ok(s-go,t-inc):
                out.add((inc,frozenset(glide(x,lattice_correction) for x in go)))
    return out

def compose(r,s):
    return {(a,c) for a,b in r for j,c in s if b==j}

def geometry(phase,x,y):
    # This regression deliberately only claims these bounded centers.
    assert -coerce(F(1,2))<=x<=coerce(F(1,2))
    assert -coerce(F(1,2))<=y<=coerce(F(1,2))
    assert Z<phase<coerce(F(1,2))
    plus=slot_intervals(phase,x,y)
    minus=slot_intervals(-phase,x,y)
    cuts={Z,P,(-B).mod(P),(-2*B).mod(P)}
    for tab,m in [(plus,0),(minus,1),(plus,2)]:
        for dic in tab:
            for lo,hi in dic.values():
                cuts.update(((lo-m*B).mod(P),(hi-m*B).mod(P)))
    cuts=sorted(cuts);rels=[]
    for lo,hi in zip(cuts,cuts[1:]):
        r=(lo+hi)/2
        r1=(r+B).mod(P);r2=(r+2*B).mod(P)
        k1=((r+B)/P).floor();k2=((r1+B)/P).floor()
        s0,t0=at(plus,r);s1,t1=at(minus,r1);s2,t2=at(plus,r2)
        rels.append(compose(transition(s0,t0,t1,k1),transition(s1,t1,t2,k2)))
    return cuts,rels

def decide(cuts,rels):
    Q={s for rel in rels for edge in rel for s in edge}
    rot=2*B
    N=1
    def symbol(r):
        return next(i for i,(a,b) in enumerate(zip(cuts,cuts[1:])) if a<r<b)
    def transfer(word):
        s=Q
        for i in word:
            s={v for u,v in rels[i] if u in s}
        return s
    while True:
        partition=sorted({Z,P}|{(c-j*rot).mod(P)
                       for c in cuts[:-1] for j in range(-N,1)})
        stable=True
        for lo,hi in zip(partition,partition[1:]):
            z=(lo+hi)/2
            word=tuple(symbol((z+j*rot).mod(P)) for j in range(-N,1))
            a=transfer(word)
            if not a:
                return False, N, word, len(Q), len(cuts)-1
            stable &= a==transfer(word[1:])
        if stable:
            return True, N, None, len(Q), len(cuts)-1
        N+=1

if __name__=="__main__":
    cases=[(F(1,5),F(0),F(0)),(F(1,7),F(1,4),F(1,3)),
           (F(1,4),F(-1,3),F(-2,5))]
    for phase,x,y in cases:
        result=decide(*geometry(coerce(phase),coerce(x),coerce(y)))
        assert not result[0]
        print(phase,x,y,result)
