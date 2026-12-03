"""Exact exceptional angle-tree feasibility, with arbitrary ordinary bends.
No geometry or cycle realizability claim. Reject only components known to be trees.
"""
from profiles import *
from math import lcm
from itertools import product
from bounds import totals,bound

def types(n,t,s,a,b):
    D=lcm(n,2) # integer scale for 1-alpha/pi
    cnt=Counter()
    for t0,nn,inv,sg in ((t,n,a,1),(s,4,b,-1)):
        h=2*D//nn
        assert 2*D%nn==0
        c1,c2,b1,b2,C,R,F=inv
        # type=(degree, signed divergence, placement sign, #negative local f)
        for deg,w,neg,k in ((1,h,0,t0-c1-c2),(2,D+h,0,c1),(3,2*D+h,0,c2),
                            (2,D,0,b1+F),(3,2*D,0,b2),(3,D,0,C),(3,D,1,R)):
            if k:cnt[deg,sg*w,sg,neg]+=k
    return D,tuple(sorted(cnt.items()))

@lru_cache(None)
def possible(D,items):
    ts=tuple(t for t,k in items); initial=tuple(k for t,k in items)
    w=tuple(t[1] for t in ts);deg=tuple(t[0] for t in ts)
    def weight(c):return sum(x*y for x,y in zip(c,w))
    def excess(c):return sum(x*(d-2) for x,d in zip(c,deg))
    def small(z):return 0<abs(z)<D
    @lru_cache(None)
    def feasible(c):
        if not small(weight(c)) or excess(c)!=-1:return False
        z=weight(c)
        for i,k in enumerate(c):
            if not k:continue
            d,wi,sg,neg=ts[i];r=list(c);r[i]-=1;r=tuple(r)
            pn=int(sg*z<0) # flow to parent
            if d==1:
                if not any(r) and pn==neg:return True
            elif d==2:
                q=weight(r)
                if small(q) and pn+int(sg*q>0)==neg and feasible(r):return True
            else:
                for x in product(*(range(j+1) for j in r)):
                    y=tuple(a-b for a,b in zip(r,x))
                    if x>y:continue
                    q,qq=weight(x),weight(y)
                    if not small(q) or not small(qq):continue
                    if pn+int(sg*q>0)+int(sg*qq>0)!=neg:continue
                    if feasible(x) and feasible(y):return True
        return False
    assert weight(initial)==0 and excess(initial)==-2
    # Any leaf can serve as root; its angle/placement is fixed.
    i=next(i for i,d in enumerate(deg) if d==1)
    c=list(initial);c[i]-=1
    return feasible(tuple(c))

def accepts(n,part,rec):
    for (t,s),(p,q,beta,a,b) in zip(part,rec):
        if beta==0 and not possible(*types(n,t,s,a,b)):return False
    return True

def main():
    for n in (5,6,8):
        _,cs=run(n);counts=Counter();rejected=Counter();mx=[]
        for part,rec,aa,bb in cs:
            a,b=totals(part,rec,aa,bb);f=F(a)+F(b)
            if n==6 and any(t==6 for t,s in part) and not ((6,0) in part and f==2):continue
            if accepts(n,part,rec):
                counts[part,f]+=1;mx.append(bound(n,a,b))
            else:rejected[part,f]+=1
        print('TREE_ANGLE_SUMMARY',n,'accepted',sum(counts.values()),'rejected',sum(rejected.values()))
        for part in sorted({p for p,f in counts}|{p for p,f in rejected}):
            print(part,'pass',*[counts[part,f] for f in range(5)],'reject',*[rejected[part,f] for f in range(5)])
        print('TREE_ANGLE_MAXIMA',n,*(max(r[i] for r in mx) for i in range(6)))
if __name__=='__main__':main()
