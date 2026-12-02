from functools import lru_cache
from itertools import product
from fractions import Fraction
from math import comb

def compositions(s,n):
    if n==1:
        yield (s,);return
    for a in range(s+1):
        for b in compositions(s-a,n-1):yield (a,)+b

def audit(p,H):
    a,b=p.numerator,p.denominator
    @lru_cache(None)
    def apex(x):
        if len(x)==1:return x[0]
        opts=[]
        for u,v in zip(x,x[1:]):
            d=abs(u-v);s=u+v
            opts.append(((d,b),) if d==s else ((d,b-a),(s,a)))
        total=0
        for z in product(*opts):
            y=tuple(v for v,w in z);weight=1
            for v,w in z:weight*=w
            total+=weight*apex(y)
        return total
    n=H+1;D=b**comb(n,2);T=n*(n+1)//2
    def W(x):
        return sum(apex(x[i:i+k])*b**(comb(n,2)-comb(k,2)) for k in range(1,n+1) for i in range(n-k+1))
    def base(e):
        total=0
        while e:
            total+=sum(e);e=tuple(u^v for u,v in zip(e,e[1:]))
        return total
    total=0;tests=0;nonbinary=0;ties=0;example=None
    for e in product((0,1),repeat=n):
        best=W(e);xbest=e;gap=best-base(e)*D
        for s in range(1,gap//(2*D)+1):
            for z in compositions(s,n):
                x=tuple(u+2*v for u,v in zip(e,z));tests+=1
                val=W(x)
                if val==W(e):ties+=1
                if val<best:best=val;xbest=x
        if xbest!=e:nonbinary+=1;example=(e,xbest,Fraction(W(e)-best,D))
        total+=best
    return Fraction(total,2**n*T*D),tests,nonbinary,ties,example

def defect_check(max_t=8):
    # A single 2 at a parity-zero site; enough padding to compute all descendants.
    for t in range(max_t+1):
        # Check one output at a time, with t+1 ancestors and source at offset j.
        for j in range(t+1):
            for seed in product((0,1),repeat=t+1):
                if seed[j]:continue
                x=list(seed);x[j]=2;y=list(seed)
                for _ in range(t):
                    x=[abs(a-b) for a,b in zip(x,x[1:])];y=[a^b for a,b in zip(y,y[1:])]
                assert x[0]-y[0]==2*int(not any(seed) and comb(t,j)%2==1),(t,j,seed,x,y)
    return 'PASS'

if __name__=='__main__':
    print('single-defect exhaustive',defect_check())
    for p in map(Fraction,['1/100','1/20','1/10','3/20','1/5']):
        for H in range(6):
            c,k,n,ties,example=audit(p,H)
            print(p,H,c,float(c),k,n,ties,example,flush=True)
