"""Finite resource-profile necessary model, no bend or word cutoff.
Local inventory (split corners d1,d2, noncorner roots d1,d2, C,R,F).
Counts are abstract inventory records, not physical layouts/dissections.
"""
from functools import lru_cache
from itertools import product, combinations_with_replacement, permutations
from collections import Counter

R=4
ZERO=(0,)*7

def add(a,b):return tuple(x+y for x,y in zip(a,b))
def resource(a):return sum(x*w for x,w in zip(a,(1,2,1,2,1,1,1)))
def B(a):return a[2]+a[3]
def F(a):return a[6]
def J(a):return sum(a[:4])
def cc(a):return B(a)+2*a[4]+F(a)
def split(a):return a[0]+a[1]

@lru_cache(None)
def local(t,p):
    ans=[]
    def rec(i,left,a):
        if i==7:
            if left==0 and split(a)<=t:ans.append(a)
            return
        w=(1,2,1,2,1,1,1)[i]
        for z in range(left//w+1):rec(i+1,left-z*w,a+(z,))
    rec(0,p,())
    return tuple(ans)

def partitions(n):
    opts=[(t,s) for t in range(n+1) for s in range(5) if t+s and (4*t+n*s)%(2*n)==0]
    def rec(t,s,i,pre):
        if (t,s)==(0,0):yield pre;return
        for j in range(i,len(opts)):
            a,b=opts[j]
            if a<=t and b<=s:yield from rec(t-a,s-b,j,pre+((a,b),))
    yield from rec(n,4,0,())

@lru_cache(None)
def comp(n,t,s):
    ans=[]
    for p in range(R+1):
        for q in range(R+1):
            if 2*n*(p-q)+4*t-n*s:continue
            m=p+q+2-t-s
            if m<0:continue
            for a,b in product(local(t,p),local(s,q)):
                z=m-B(a)-B(b)-F(a)-F(b)
                if z<0 or z%2:continue
                beta=z//2
                if beta==0:
                    # A23: square-only tree has no split square corner,
                    # no nonflat triple or boundary fork in either placement.
                    if t==0 and (split(b) or a[3] or b[3] or a[4] or a[5] or b[4] or b[5]):continue
                    # n=6 source-only tree: all true angles multiples pi/3,
                    # hence a 120-degree target corner cannot have 3 sectors.
                    if n==6 and s==0 and a[1]:continue
                ans.append((p,q,beta,a,b))
    return tuple(ans)

@lru_cache(None)
def square_whole(a):
    # All real boundary layouts modulo cyclic starting corner, plus owners.
    # A valence-2 split corner has a third distinct sector owner.
    c1,c2,b1,b2,_,_,_=a
    if J(a)<2 or B(a)==0 or c1+2*c2>2 or 4+c1+c2>2*J(a):return ()
    # positions 0,2,4,6 are corners, 1,3,5,7 are sides. Repeated open
    # side positions represent distinct, cyclically ordered roots.
    ws=set()
    from itertools import combinations
    for corners in combinations((0,2,4,6),c1+c2):
        for cd in set(permutations((1,)*c1+(2,)*c2)):
            for sides in combinations_with_replacement((1,3,5,7),b1+b2):
                for bd in set(permutations((1,)*b1+(2,)*b2)):
                    roots=sorted(list(zip(corners,cd))+list(zip(sides,bd)),key=lambda x:x[0]);j=len(roots)
                    # Each cyclic boundary interval has one owner. Neighboring
                    # owners distinct at every root by one-sector property.
                    for own in product(range(3),repeat=j):
                        if any(own[i]==own[(i+1)%j] for i in range(j)):continue
                        sets=[set() for _ in range(3)]
                        for i,(x,d) in enumerate(roots):
                            y=roots[(i+1)%j][0]+(8 if i==j-1 else 0)
                            sets[own[i]].update(z%8 for z in range(0,16,2) if x<=z<=y)
                            if x%2==0 and d==2:
                                third=3-own[i-1]-own[i]
                                sets[third].add(x)
                        if all(len(s)<=2 and all((x+4)%8 not in s for x in s) for s in sets):
                            ws.add(4-len(set(sides)));break
    return tuple(sorted(ws))

@lru_cache(None)
def cornerfree(p):
    # Aggregate all corner-free components. Their total resources agree.
    # This ignores component/cycle allocation and so is a safe relaxation.
    return tuple(product(local(0,p),repeat=2))

def run(n):
    out=Counter();coarse=Counter();inventories=set(); cases=set()
    for part in partitions(n):
        opts=[comp(n,t,s) for t,s in part]
        if any(not x for x in opts):continue
        mins=[(sum(min(r[0] for r in x) for x in opts[i:]),sum(min(r[1] for r in x) for x in opts[i:])) for i in range(len(part)+1)]
        def rec(i,p,q,a,b,records):
            if p+mins[i][0]>R or q+mins[i][1]>R:return
            if i==len(part):
                if p!=q:return # leftover corner-free resources must agree
                for aa,bb in cornerfree(R-p):
                    ap,bs=add(a,aa),add(b,bb)
                    if J(ap)<2 or J(bs)<2 or cc(bs)-cc(ap)!=n-4:continue
                    wh=square_whole(bs)
                    if not wh:continue
                    Ftot=F(ap)+F(bs)
                    if not any(w%2==0 or Ftot>0 for w in wh):continue
                    key=(part,records,aa,bb)
                    # eliminate swapping equal (t,s) component labels by order
                    if key in cases:continue
                    cases.add(key);out[(part,Ftot)]+=1;inventories.add((ap,bs))
                return
            t,s=part[i]
            for r in opts[i]:
                x,y,beta,aa,bb=r
                if p+x+mins[i+1][0]>R or q+y+mins[i+1][1]>R:continue
                if i and part[i-1]==part[i] and records[-1]>r:continue
                rec(i+1,p+x,q+y,add(a,aa),add(b,bb),records+(r,))
        rec(0,0,0,ZERO,ZERO,())
    print('n',n,'profiles',sum(out.values()),'inventory pairs',len(inventories))
    for part in sorted(set(p for p,f in out)):
        print(part, 'F=0..4',*[out[part,f] for f in range(5)])
    return out,cases

# B7 direct theorem: if all six source corners are in one component,
# only t=6,s=0 with exactly two source flats remains after the paper proof.
if __name__=='__main__':
    for n in (5,8):run(n)
    out,cases=run(6)
    removed=0;remaining_single=0
    for part,rs,aa,bb in cases:
        single=next(((t,s) for t,s in part if t==6),None)
        if single is None:continue
        f=sum(F(r[3])+F(r[4]) for r in rs)+F(aa)+F(bb)
        if single==(6,0) and f==2:
            remaining_single+=1
            assert sum(F(r[3]) for r in rs)==2 and F(aa)==0
        else:removed+=1
    assert removed==16 and remaining_single==2
    print('B7 paper pruning: removed',removed,'remaining hexagon profiles',len(cases)-removed,'single-component profiles',remaining_single)
    # Exact disk threshold rho^2=2/(3sqrt(3))<25/64;
    # both sides positive, square 128<75sqrt(3).
    assert 128**2<3*75**2
