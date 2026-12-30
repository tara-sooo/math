"""Check P rows for the five-piece precursor experiment."""
from collections import Counter
from functools import lru_cache
from itertools import product
import sys

from count import (D, K, PHI, S, ROOT3, box, red_tiles, axes, projection,
                   restrict, sweep, Q)
from turns import normalize


def read(data):
    it=iter(map(int,data.split()))
    index=next(it)
    root=None
    def coord():
        nonlocal root
        a,b,c,d=(next(it) for _ in range(4))
        if root is None:
            root=2 if c or d else 1
        if root==2:
            assert a==b==0
            return Q(c,d)
        assert c==d==0
        return Q(a,b)
    p=coord()
    assert (root,p) in ((1,Q(48,48)),(1,Q(144,48)),(2,Q(72,24)),(2,Q(48,48)))
    row=[[]]
    for i in range(5):
        restart,label,n=next(it),next(it),next(it)
        if restart:row.append([])
        row[-1].append(tuple((coord(),coord()) for _ in range(n)))
    assert list(it)==[]
    return index,(root,p),tuple(map(tuple,row))


@lru_cache(None)
def ordered(q):
    return min(q[j:]+q[:j] for j in range(len(q)))


@lru_cache(None)
def left(q):
    a=q[0][0]
    for x,y in q:
        if (a-x).positive():
            a=x
    return a


@lru_cache(None)
def anchored(p,q):
    x=left(q)
    dx=normalize(x,p)-x
    return ordered(tuple((a+dx,b) for a,b in q))


def canonical(p,row):
    bot=row[0][0][1]
    for q in row:
        for x,y in q:
            if (bot-y).positive():bot=y
    origins={x for q in row for x,y in q if y==bot}
    assert origins
    return min(tuple(sorted(anchored(p,tuple((x-a,y) for x,y in q))
                            for q in row)) for a in origins)


def expand(scale,row):
    r0,p=scale
    h=Q(0)
    for q in sum(row,()):
        for x,y in q:
            if (y-h).positive():
                h=y
    assert h*p*r0==Q(6*48*48,3*48*48)
    for r,s in product((1,-1),repeat=2):
        yield tuple(sorted(canonical(p,tuple(tuple((x*r,y if s==1 else h-y)
                                      for x,y in q[::r*s]) for q in block)) for block in row))


@lru_cache(None)
def measure(z,root):
    return (z.a+z.b*ROOT3)*D*box(root).root()/48


@lru_cache(None)
def events(scale,tilt,q):
    root,p=scale
    speed=measure(p,root)
    assert (speed-1).lo>0 and (3-speed).lo>0
    w=box(3)/speed
    assert (w-PHI*S/2).lo>0
    l=w/K
    c=tilt*(1-l*l).root()
    b=tuple((measure(x,root),measure(y,root)) for x,y in q)
    out=[]
    for label,xy in red_tiles():
        a=tuple((c*x+l*y,l*x-c*y) for x,y in xy)
        if max(v.hi for u,v in a)<=0 or min(v.lo for u,v in a)>=w.hi:
            continue
        data=[]
        for n in axes(a)+axes(b):
            mn,mx=projection(a,n)
            lo,hi=projection(b,n)
            v=speed*n[0]
            data.extend(((mx-lo,-v),(hi-mn,v)))
        for m in range(-8,9):
            slacks=[(a0+b0*m,b0) for a0,b0 in data]
            outer=restrict(slacks,1)
            if outer:
                out.append((label+(m,),restrict(slacks,0),outer))
    return out


def main(kind,path):
    mapped=set()
    rows=set()
    with open(path) as f:
        for line in f:
            i,p,row=read(line)
            mapped.add(i)
            rows.add((p,tuple(tuple(sorted(ordered(q) for q in part)) for part in row)))
    print('inputs represented',len(mapped),'unexpanded rows',len(rows),flush=True)
    cases={(p,t) for p,row in rows for t in expand(p,row)}
    print('orientations',len(cases),flush=True)
    expected={'stem':(49,211,256),'fan':(11,83,110)}
    assert (len(mapped),len(rows),len(cases))==expected[kind]
    stats=Counter()
    for p,row in sorted(cases):
        for tilt in (1,-1):
            lower=0
            for block in row:
                data=[t for q in block for t in events(p,tilt,q)]
                lower+=min(x for x,y,t in sweep(data))
            stats[p,len(row),lower]+=1
            assert lower>=11
    for p in sorted({k[0] for k in stats}):
        group=[(v,n) for (q,k,v),n in stats.items() if q==p]
        print('period code',p,'cases',sum(n for v,n in group),
              'lower bound',min(v for v,n in group))


if __name__=='__main__':
    main(*sys.argv[1:])
