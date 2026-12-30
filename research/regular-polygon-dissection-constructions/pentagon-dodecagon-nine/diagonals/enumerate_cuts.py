"""Convex partitions on lines joining pairs of dodecagon vertices."""
from collections import Counter, defaultdict
from fractions import Fraction
from functools import lru_cache
from itertools import combinations, permutations, product, chain
import sys


class Q(tuple):
    """a+b sqrt(3), with rational coefficients."""
    def __new__(cls, a=0, b=0):
        return tuple.__new__(cls,(a,b))

    def __add__(s,t):
        return Q(s[0]+t[0],s[1]+t[1])

    def __sub__(s,t):
        return Q(s[0]-t[0],s[1]-t[1])

    def __neg__(s):
        return Q(-s[0],-s[1])

    def __mul__(s,t):
        return Q(s[0]*t[0]+3*s[1]*t[1],s[0]*t[1]+s[1]*t[0])

    def __truediv__(s,t):
        h=t[0]**2-3*t[1]**2
        p=s*Q(t[0],-t[1])
        return Q(Fraction(p[0],h),Fraction(p[1],h))

    def sign(s):
        a,b=s
        x=a if a*a>3*b*b else b
        return (x>0)-(x<0)


def sub(u,v):
    return u[0]-v[0],u[1]-v[1]


def det(u,v):
    return u[0]*v[1]-u[1]*v[0]


def dot(u,v):
    return u[0]*v[0]+u[1]*v[1]


def turn(a,b,c):
    return det(sub(points[b],points[a]),sub(points[c],points[a])).sign()


# Coordinates are in units of 1/12 of one side.
A,B,C=Q(6),Q(6,6),Q(12,6)
D=tuple(range(12))
points=[(C,A),(B,B),(A,C),(-A,C),(-B,B),(-C,A),
        (-C,-A),(-B,-B),(-A,-C),(A,-C),(B,-B),(C,-A)]
lines=[(a,b) for a,b in combinations(D,2) if 1<b-a<11]
ids={p:i for i,p in enumerate(points)}
incident=defaultdict(set)
meet={}
for i,(a,b) in enumerate(lines):
    for j,(c,d) in enumerate(lines):
        if a<c<b<d:
            v,u=sub(points[b],points[a]),sub(points[d],points[c])
            t=det(sub(points[c],points[a]),u)/det(v,u)
            loc=tuple(x+y*t for x,y in zip(points[a],v))
            z=tuple(Q(int(x),int(y)) for x,y in loc)
            assert z==loc
            k=ids.setdefault(z,len(points))
            if k==len(points):
                points.append(z)
            meet[i,j]=meet[j,i]=k
            incident[k].update([i,j])
assert len(points)==313

through,ray,rank={},{},{}
rays=defaultdict(list)
for i,(a,b) in enumerate(lines):
    on=[a,b]+[x for x,ls in incident.items() if i in ls]
    for v in on[2:]:
        rays[v]+=[a,b]
    h=sub(points[b],points[a])
    for v,w in combinations(on,2):
        through[v,w]=through[w,v]=i
        if dot(h,sub(points[w],points[v])).sign()<0:
            v,w=w,v
        ray[v,w],ray[w,v]=(a+b+7)%24,(a+b+19)%24
        rank[v,w],rank[w,v]=1,-1
for a in D:
    b=(a+1)%12
    ray[a,b],ray[b,a]=(2*a+8)%24,(2*a+20)%24

group=[]
for sign,shift in product((1,-1),D):
    g=[(sign*x+shift)%12 for x in D]
    image=[lines.index(tuple(sorted([g[a],g[b]]))) for a,b in lines]
    for v in range(12,len(points)):
        i,j=sorted(incident[v])[:2]
        g.append(meet[image[i],image[j]])
    assert len(set(g))==len(points)
    group.append(g)
sides=[tuple(turn(a,b,x) for x in range(len(points))) for a,b in lines]


def key(parts):
    return tuple(sorted(tuple(sorted(q)) for q in parts))


def unique(shapes):
    seen=set()
    for sh in shapes:
        if key(sh) in seen:
            continue
        for g in group:
            seen.add(key(tuple(g[x] for x in q) for q in sh))
        yield sh


@lru_cache(None)
def splits(poly):
    """Complete straight cuts of a current face."""
    pairs=[]
    for j,row in enumerate(sides):
        sig=[row[t] for t in poly]
        if 1 not in sig or -1 not in sig:
            continue
        a,b=[],[]
        for i,x in enumerate(poly):
            if sig[i]*sig[i-1]<0:
                v=meet[j,through[poly[i-1],x]]
                a.append(v)
                b.append(v)
            if sig[i]>=0:
                a.append(x)
            if sig[i]<=0:
                b.append(x)
        pairs.append((tuple(a),tuple(b)))
    return tuple(pairs)


def split(shapes):
    for sh in shapes:
        for i,q in enumerate(sh):
            for pair in splits(q):
                yield sh[:i]+sh[i+1:]+pair


def arc(order,a,b):
    k=order.index(a)
    return (order+order)[k:k+(order.index(b)-k)%len(order)+1]


def fan(poly,size):
    """A strict fan in the whole polygon or one side of a chord."""
    for t,ar in rays.items():
        if len(ar)<size or not all(turn(poly[i-1],x,t)>0 for i,x in enumerate(poly)):
            continue
        ends=[]
        for x in ar:
            if x in poly:
                ends.append(x)
                continue
            j=next(through[v,poly[i-1]] for i,v in enumerate(poly)
                   if (v,poly[i-1]) in through)
            ends.append(meet[j,through[x,t]])
        for us in combinations(ends,size):
            order=tuple(sorted(us,key=lambda x:ray[t,x]))
            if max((ray[t,x]-ray[t,order[i-1]])%24 for i,x in enumerate(order))>=12:
                continue
            boundary=list(poly)
            for x in us:
                if x in boundary:
                    continue
                k=next(i for i,w in enumerate(boundary) if
                       (boundary[i-1],w) in through and
                       through.get((boundary[i-1],x))==through[boundary[i-1],w] and
                       rank[boundary[i-1],x]==rank[x,w])
                boundary.insert(k,x)
            yield tuple((t,)+tuple(y for y in arc(boundary,order[i-1],x)
                                    if y<12 or y in (order[i-1],x))
                        for i,x in enumerate(order))


def cut_then_y(first):
    for pair in first:
        for i in (0,1):
            for pieces in fan(pair[i],3):
                yield (pair[1-i],)+pieces


def double_y():
    def handles(t,s):
        for x,y in permutations(rays[t],2):
            u,v,w=ray[t,x],ray[t,y],ray[t,s]
            if all(0<h<12 for h in [(v-u)%24,(w-v)%24,(u-w)%24]):
                yield x,y

    for i in range(len(lines)):
        options=[p for p,ls in incident.items() if i in ls and len(ls)>=3]
        for p,q in combinations(options,2):
            for (a,b),(c,d) in product(handles(p,q),handles(q,p)):
                if sum((v-u)%12 for u,v in zip((a,b,c,d),(b,c,d,a)))!=12:
                    continue
                yield ((p,)+arc(D,a,b),(q,)+arc(D,c,d),
                       (q,p)+arc(D,b,c),(p,q)+arc(D,d,a))


def wheels():
    """Three interior vertices forming a triangular cell, with one arm each."""
    for i,j,k in combinations(range(len(lines)),3):
        if not all(pair in meet for pair in [(i,j),(j,k),(k,i)]):
            continue
        x,y,z=meet[i,j],meet[j,k],meet[k,i]
        if x==y:
            continue
        if turn(x,y,z)<0:
            y,z=z,y
        a=(x,y,z)
        possible=[]
        for l,t in enumerate(a):
            possible.append([v for v in rays[t] if turn(t,v,a[(l+1)%3])>=0
                             and turn(t,a[l-1],v)>=0])
        for outer in product(*possible):
            if sum((v-outer[l-1])%12 for l,v in enumerate(outer))!=12:
                continue
            sh=[a]
            for l,v in enumerate(outer):
                u=(a[l],a[l-1])+arc(D,outer[l-1],v)
                sh.append(tuple(t for j,t in enumerate(u) if turn(u[j-1],t,u[(j+1)%len(u)])))
            yield tuple(sh)


def all_shapes():
    first=list(unique(split([(D,)])))
    second=list(unique(split(first)))
    three=list(unique(fan(D,3)))
    yield from first
    yield from second
    yield from three
    yield from unique(chain(split(second),split(three),cut_then_y(first),
                            fan(D,4),double_y(),wheels()))


def angles(q):
    return tuple((ray[x,q[i-1]]-ray[x,q[(i+1)%len(q)]])%24 for i,x in enumerate(q))


@lru_cache(None)
def grouped(a,m,n):
    """Can the corners make m straight totals and n full totals?"""
    if not a:
        return m==n==0
    extra=len(a)-2*m-3*n
    if m+n==0 or extra<0 or sum(x>=10 for x in a)>m+2*n:
        return False

    def finish(left,need,budget,upper):
        if not need:
            yield left
            return
        if not budget:
            return
        for i in range(len(left)-1,-1,-1):
            x=left[i]
            if x>need or x>upper or (i+1<len(left) and left[i+1]==x):
                continue
            yield from finish(left[:i]+left[i+1:],need-x,budget-1,x)

    if m:
        for rem in finish(a[:-1],12-a[-1],1+extra,11):
            if grouped(rem,m-1,n):
                return True
    if n:
        for rem in finish(a[:-1],24-a[-1],2+extra,11):
            if grouped(rem,m,n-1):
                return True
    return False


def budget(sh,minimum=2):
    a=tuple(sorted(t for q in sh for t in angles(q)))
    assert 0<min(a)<=max(a)<12
    assert sum(a)==12*(len(a)-2*len(sh))
    assert sum((det(points[q[i-1]],points[v]) for q in sh
                for i,v in enumerate(q)),Q())==Q(1728,864)
    s=sum(a)//12
    for m in range(min(s,4*len(sh)-s),minimum-1,-1):
        if (s-m)%2==0 and grouped(a,m,(s-m)//2):
            return m
    return 0


def emit(minimum=2,limit=4):
    print(len(points))
    for x,y in points:
        print(*x,*y)
    total,survive=Counter(),Counter()
    for i,sh in enumerate(all_shapes()):
        if len(sh)>limit:
            break
        total[len(sh)]+=1
        m=budget(sh,minimum)
        if m:
            survive[len(sh)]+=1
            print(i,len(sh),m)
            for q in sh:
                print(len(q),*q,*(ray[v,q[(j+1)%len(q)]] for j,v in enumerate(q)))
    print('subdivisions',sorted(total.items()),file=sys.stderr)
    print('angle survivors',sorted(survive.items()),file=sys.stderr)


if __name__=='__main__':
    emit(1 if '--paired' in sys.argv else 2,3 if '--three' in sys.argv else 4)
