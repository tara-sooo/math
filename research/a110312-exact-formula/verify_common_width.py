#!/usr/bin/env python3
"""Exact formal direction / signed-area replay for COMMON-WIDTH and COMPLEMENTARY-BANDS.
No floats, no dependencies. Units are 4d; x=exp(pi i/n), x^n=-1. Equality in the
nonminimal quotient already implies equality at the real geometric root.
Geometric positivity/Jordan statements rely on the inequalities in the proofs.
"""
from collections import Counter
from argparse import ArgumentParser

class Ring:
    def __init__(self,n): self.n=n
    def red(self,e,k=1):
        q,r=divmod(e,self.n)
        return (r,k if q%2==0 else -k)
    def u(self,j,k=4):
        r,v=self.red(2*j-3,k);return {r:v}
    def add(self,*aa):
        c=Counter()
        for a in aa:c.update(a)
        return {e:v for e,v in c.items() if v}
    def neg(self,a):return {e:-v for e,v in a.items()}
    def minus(self,a,b):return self.add(a,self.neg(b))
    def conj(self,a):
        c=Counter()
        for e,k in a.items():
            r,v=self.red(-e,k);c[r]+=v
        return {e:k for e,k in c.items() if k}
    def prod(self,a,b):
        c=Counter()
        for e,k in a.items():
            for f,l in b.items():
                r,v=self.red(e+f,k*l);c[r]+=v
        return {e:k for e,k in c.items() if k}
    def det(self,a,b):
        t=self.prod(self.conj(a),b);return self.minus(t,self.conj(t))
    def twice_i_area(self,word):
        p={};s={}
        for v in word:
            s=self.add(s,self.det(p,v));p=self.add(p,v)
        assert not p, 'open polygon'
        return s
    def rev(self,a):return [self.neg(e) for e in reversed(a)]
    def walk(self,a):return self.add(*a)
    def R(self,a,k):
        aa={}
        for e,l in a.items():
            r,v=self.red(e+k,l);aa[r]=v
        return aa

def replay(n,full=True):
    T=Ring(n);m=n//2;add=T.add;rev=T.rev;area=T.twice_i_area;u=T.u
    a,b,c=[u(i) for i in (1,2,3)];w=add(a,b)
    assert T.conj(w)==w
    summ=Counter();paired={};f_ends=[];o_ends=[];start={}
    sigend=T.walk([u(i) for i in range(1,m+1)])
    count=0
    for i,t in enumerate(range(m,2,-2)):
        C=[u(k) for k in range(t,2,-1)]
        C1=[u(k,4-(1 if k==3 else 0)) for k in range(t,2,-1)]
        trim=2 if m%2 else 4
        C2=[u(k,4-(1 if k==3 else 0)-(trim if k==t else 0)) for k in range(t,2,-1) if 4-(1 if k==3 else 0)-(trim if k==t else 0)>0]
        T1=T.walk(C1);T2=T.walk(C2);V=T.walk(C)
        K=[a,b]+C+rev([b,a])+rev(C)
        P1=[a,b]+C1+rev([a,b])+rev(C1)
        H=[a,b,u(3,1)]+rev([u(3,1),b,a])
        assert add(area(P1),area(H))==area(K)
        # Immutable-bottom (physical start) band F_O, movable core, F_E
        h0=u(t,trim);h1=u(3,1)
        bottom=[a,b,h0]+rev([h0,w])
        mid=[w]+C2+rev([w])+rev(C2)
        top=[w,h1]+rev([h1,b,a])
        assert add(area(bottom),area(mid),area(top))==area(K)
        summ.update(area(K));paired[t]=C2
        ang=4*i
        assert T.R(h0,ang)==u(m,trim)  # lower cuts have the same physical shift
        assert add(start,T.R(w,ang),T.R(V,ang))==sigend
        endpoint=add(start,T.R(w,ang))
        o_ends.append((start,endpoint,add(start,u(m,trim)),add(endpoint,u(m,trim))))
        f_ends.append((T.R(a,ang),T.R(c,ang)))
        start=endpoint;count+=1
    for xy,zz in zip(o_ends,o_ends[1:]):
        assert xy[1]==zz[0] and xy[3]==zz[2]
    for xy,zz in zip(f_ends,f_ends[1:]):assert xy[1]==zz[0]
    if m%2==0:
        # Final L2 rhombus
        summ.update(area([u(m-1),u(m)]+rev([u(m),u(m-1)])))
    F=[u(j) for j in range(1,m+1)]
    assert {e:k for e,k in summ.items() if k}==area(F+rev(list(reversed(F))))
    Cstar=[u(k,4-(1 if k==3 else 0)-(1 if k==m else 0)) for k in range(m,2,-1)]
    assert T.add(T.walk(Cstar),T.conj(T.walk(Cstar)))=={}  # endpoints vertically aligned
    pairs=0;singles=0
    for t in sorted(paired):
        tt=m+(3 if m%2 else 4)-t
        if t==tt:singles+=1;continue
        if t>tt:continue
        p=[T.neg(T.conj(v)) for v in reversed(paired[tt])]
        q=paired[t]
        if m%2:
            assert T.add(p[-1],q[0])==Cstar[m-t]
            assert p[:-1]+[T.add(p[-1],q[0])]+q[1:]==Cstar
        else:
            assert p+q==Cstar
        pairs+=1
    assert 2*pairs+singles==count
    return count,pairs,singles

if __name__=="__main__":
    p=ArgumentParser();p.add_argument('--max-n',type=int,default=110);args=p.parse_args()
    ns=list(range(8,args.max_n+1,2))
    vals=[replay(n) for n in ns]
    print('all exact checks passed:',len(ns),'regular even polygons;',sum(r[0] for r in vals),'peelings;',sum(r[1] for r in vals),'complementary pairs;',sum(r[2] for r in vals),'singletons')

