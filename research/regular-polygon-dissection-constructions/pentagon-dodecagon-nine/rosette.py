"""PT overlay bound using patches of the square-triangle dodecagon tiling.

Each strip block is freely translatable. For a lower bound ignore global
reuse of a source atom, adjacency and the shape of intersection components.
"""
from collections import defaultdict
from fractions import Fraction as F
from functools import lru_cache
from itertools import permutations

import tt
from count import box, measured, axes, projection, restrict
from strips import Q, Z, DIR

O=(Z,Z)
ONE=Q(2)
TRI=Q(0,1)


def add(a,b):
    return a[0]+b[0],a[1]+b[1]


def sub(a,b):
    return a[0]-b[0],a[1]-b[1]


def rosette():
    for i in range(0,12,2):
        u,v=DIR[i],DIR[(i+2)%12]
        n,m=DIR[i+1],DIR[i-1]
        yield (O,u,v)
        yield (v,u,add(u,n),add(v,n))
        yield (u,add(u,m),add(u,n))


def block(p,word,y):
    """All cells in one aligned strip block, up to horizontal period p."""
    a=0
    for letter in word:
        for j in range(p):
            x=Q(2*j+a)
            u,v=(x,y),(x+ONE,y)
            if letter=='S':
                yield (u,v,(v[0],y+ONE),(x,y+ONE))
            else:
                yield (u,v,(x+Q(1),y+TRI))
                yield (v,(x+Q(3),y+TRI),(x+Q(1),y+TRI))
        if letter=='S':
            y+=ONE
        else:
            y+=TRI
            a=(a+1)%2


def half(x):
    assert x.a%2==x.b%2==0
    return Q(x.a//2,x.b//2)


def images():
    # Any motion matching even one whole atom is on the 30-degree grid.
    for a,b in DIR:
        for sign in [1,-1]:
            def transform(z):
                x,y=z
                return half(a*x-b*y*sign),half(b*x+a*y*sign)
            yield tuple(tuple(map(transform,q)) for q in rosette())


def shift(q,v):
    return frozenset(add(z,v) for z in q)


@lru_cache(None)
def patches(p,cells):
    # The anchor cell is always in repeat zero. Only relative repeats
    # -2 through 2 could fit inside the diameter of the dodecagon.
    targets={shift(q,(Q(2*p*m),Z)):(i,m)
             for i,q in enumerate(cells) for m in range(-2,3)}
    options=[set() for _ in cells]
    for pose in images():
        for k,q in enumerate(cells):
            dest=frozenset(q)
            for t in pose:
                if len(t)!=len(q):
                    continue
                delta=sub(min(q),min(t))
                if shift(t,delta)!=dest:
                    continue
                patch=frozenset(targets[v] for w in pose if (v:=shift(w,delta)) in targets)
                assert (k,0) in patch
                options[k].add(patch)
    assert all(options)
    return tuple(tuple(a for a in v if not any(a<b for b in v)) for v in options)


def score_function(p,cells):
    opts=patches(p,cells)

    @lru_cache(None)
    def cover(s):
        if not s:
            return 0
        i,m=min(s)
        rest={s-frozenset((j,n+m) for j,n in patch) for patch in opts[i]}
        if not all(rest):
            return 1
        return 1+min(cover(r) for r in rest if not any(t<r for t in rest))
    return cover


def overlap_intervals(xy,uv,period):
    data=[]
    for n in axes(xy)+axes(uv):
        mn,mx=projection(xy,n)
        lo,hi=projection(uv,n)
        v=period*n[0]
        data.extend(((mx-lo,-v),(hi-mn,v)))
    for m in range(-6,7):
        interval=restrict([(a+b*m,b) for a,b in data],0)
        if interval:
            yield m,interval


def frame(p,red,tilt):
    k,tiles=red
    period=measured(Q(2*p))
    w=box(3)/period
    sine=w/k
    if (sine-1).lo>0:
        return None
    c=tilt*(1-sine*sine).root()
    assert (k-1).lo>0 and (box(5)-k-period/2).lo>0 and (period-1).lo>0
    active=[]
    for t in tiles:
        assert min((x+1).lo for x,y in t)>0 and max((x- k*6).hi for x,y in t)<0
        for j in range(-6,7):
            poly=tuple((x+k*(2*j),y) for x,y in t)
            ab=tuple((c*x+sine*y,sine*x-c*y) for x,y in poly)
            if max(b.hi for a,b in ab)>0 and min(b.lo for a,b in ab)<w.hi:
                active.append(ab)
    return period,active


@lru_cache(None)
def intersections(period,reds,q):
    uv=tuple((measured(x),measured(y)) for x,y in q)
    return tuple((i,m,t) for i,xy in enumerate(reds)
                 for m,t in overlap_intervals(xy,uv,period))


def minimum(p,period,red,word,y):
    cells=tuple(block(p,word,y))
    cover=score_function(p,cells)
    events={F(0),F(1)}
    intervals=[]
    for j,q in enumerate(cells):
        for i,m,(a,b) in intersections(period,red,q):
            intervals.append((i,(j,m),a,b))
            events.update(t for t in (a,b) if 0<t<1)

    def score(t):
        hit=defaultdict(set)
        for i,z,a,b in intervals:
            if a<t<b:
                hit[i].add(z)
        return sum(cover(frozenset(s)) for s in hit.values())
    return min(map(score,events))


def check(p,red,tilt):
    f=frame(p,red,tilt)
    if not f:
        return {}
    period,tiles=f

    @lru_cache(None)
    def get(subword,y):
        return minimum(p,period,tuple(tiles),subword,y)

    def best(word,y):
        if not word:
            return 0
        z=y
        candidates=[]
        for i,c in enumerate(word,1):
            z+=ONE if c=='S' else TRI
            candidates.append(get(word[:i],y)+best(word[i:],z))
        return min(candidates)

    orders=sorted(set(map(''.join,permutations('ST'*(6//p)))))
    return {word:best(word,Z) for word in orders}


if __name__=='__main__':
    for p,expected,tests in [(3,12,8),(6,14,12)]:
        verified=[]
        for j,red in enumerate(tt.rows(True)):
            for tilt in (-1,1):
                values=check(p,red,tilt)
                if values:
                    print(p,j,tilt,values,flush=True)
                    verified.append(min(values.values()))
        assert len(verified)==tests and min(verified)==expected
        print('period',p,'lower bound',min(verified))
