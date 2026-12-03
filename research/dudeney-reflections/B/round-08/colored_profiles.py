"""Refine B7 resource inventories by A29 and actual boundary terminal colors.
Counts of necessary profiles, not physical dissections. Standard library only.
"""
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent.parent/'round-07'))
from tree_angles import *
from itertools import combinations_with_replacement,permutations,product

CAP={5:3,6:3,8:4}

def multiset_perms(xs):
    c=Counter(xs);n=len(xs)
    def rec(p):
        if len(p)==n:yield p;return
        for x in sorted(c):
            if c[x]:
                c[x]-=1;yield from rec(p+(x,));c[x]+=1
    yield from rec(())

def pair(x,y):return tuple(sorted((x,y)))

def owner_ok(n,corners,roots,h):
    # roots in cyclic order, each (pos,color,valence). Odd pos denotes an open side.
    j=len(roots)
    if j<2:return False
    for own0 in product(range(3),repeat=j-1):
        own=(0,)+own0
        if any(own[i]==own[(i+1)%j] for i in range(j)):continue
        sets=[set() for _ in range(3)]
        for i,(x,c,d) in enumerate(roots):
            y=roots[(i+1)%j][0]+(2*n if i==j-1 else 0)
            sets[own[i]].update(z//2%n for z in range(0,4*n,2) if x<=z<=y)
            if x%2==0 and d==2:sets[3-own[i-1]-own[i]].add(x//2)
        if any(len(s)>h for s in sets):continue
        if n==4 and any(any((v+2)%4 in s for v in s) for s in sets):continue
        return True
    return False

def layouts(n,records,h):
    """All boundary color rows with a permissible cyclic owner assignment."""
    c=[];o=[]
    for i,(t,c1,c2,b1,b2) in enumerate(records):
        c.extend([(i,0)]*(t-c1-c2)+[(i,1)]*c1+[(i,2)]*c2)
        o.extend([(i,1)]*b1+[(i,2)]*b2)
    assert len(c)==n
    for cs in multiset_perms(c):
        if cs!=min(cs[j:]+cs[:j] for j in range(n)):continue
        for idx in combinations_with_replacement(range(n),len(o)):
            for os in multiset_perms(o):
                rs=[(2*i,z,d) for i,(z,d) in enumerate(cs) if d]
                rs.extend((2*i+1,z,d) for i,(z,d) in zip(idx,os));rs.sort(key=lambda v:v[0])
                if not owner_ok(n,cs,rs,h):continue
                # Side rows have all their corner and root endpoint colors in order.
                rows=[[z] for z,d in cs]
                for i,(z,d) in zip(idx,os):rows[i].append(z)
                for i,r in enumerate(rows):r.append(cs[(i+1)%n][0])
                yield tuple(map(tuple,rows))

@lru_cache(None)
def layout_signatures(n,records,h):
    """Distinct boundary color-count signatures, with the actual owner packing."""
    ans=set()
    for rows in layouts(n,records,h):
        A=Counter(pair(x,y) for r in rows for x,y in zip(r,r[1:]))
        W=Counter(pair(*r) for r in rows if len(r)==2)
        ans.add((tuple(sorted(A.items())),tuple(sorted(W.items()))))
    return tuple(sorted(ans))

def side_record(part,rec,free,which):
    return tuple((ts[which],*r[3+which][:4]) for ts,r in zip(part,rec))+((0,*free[:4]),)

def f1_options(color,colors):
    # Exactly one flat; long/short/short are distinct degree-one terminals.
    for x,y in combinations_with_replacement(range(colors+2),2):
        yield Counter((pair(x,y),pair(x,color),pair(y,color)))

def check(n,part,rec,aa,bb,f):
    P=layout_signatures(n,side_record(part,rec,aa,0),CAP[n])
    S=layout_signatures(4,side_record(part,rec,bb,1),2)
    if not P or not S:return False
    if f==1:
        ff=[i for i,r in enumerate(rec) if F(r[3])+F(r[4])]
        if F(aa)+F(bb):ff.append(len(part))
        assert len(ff)==1
        partials=list(f1_options(ff[0],len(part)+1))
    elif f==0:partials=[Counter()]
    else:partials=None
    for pa,pw in P:
        for sa,sw in S:
            W=sum(v for _,v in sw)
            if not W:continue # A29.3
            oddw={k for k,v in sw if v%2}
            if len(oddw)>f:continue # A19.1, each odd color needs a partial terminal length1
            if partials is None:return True
            a=Counter(dict(pa))+Counter(dict(sa))
            for pp in partials:
                if not oddw<=pp.keys():continue
                # Exact terminal pair colors must occur in even multiplicities.
                if all(v%2==0 for v in (a+pp).values()):return True
    return False

def main():
    for n in (5,6,8):
        _,cs=run(n);co=Counter();rejs=Counter();mx=[];old=0
        for part,rec,aa,bb in cs:
            a,b=totals(part,rec,aa,bb);f=F(a)+F(b)
            if n==6 and any(t==6 for t,s in part) and not ((6,0) in part and f==2):continue
            if not accepts(n,part,rec):continue
            old+=1
            h=CAP[n]
            if n+split(a)>h*J(a) or n+a[0]+2*a[1]>3*h:
                rejs['A29 source packing']+=1;continue
            if not check(n,part,rec,aa,bb,f):
                rejs['cyclic owner/color']+=1;continue
            co[part,f]+=1;mx.append(bound(n,a,b))
        print('B8_RESULT',n,'B7',old,'pass',sum(co.values()),'reject',dict(sorted(rejs.items())),flush=True)
        for p in sorted({p for p,f in co}):print(p,'pass',*[co[p,f] for f in range(5)])
        if mx:print('B8_MAXIMA',n,*[max(x[i] for x in mx) for i in range(6)])
        print('layout cache',layout_signatures.cache_info(),flush=True)
if __name__=='__main__':main()
