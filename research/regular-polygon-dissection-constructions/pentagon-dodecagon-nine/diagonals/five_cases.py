"""Five parts, at most one interior junction. Stream pack.cpp inputs."""
from collections import Counter
from itertools import combinations
import sys
from enumerate_cuts import D, arc, budget, points, ray, rays, split, unique


def chords(n):
    t=[(D,)]
    for _ in range(n):
        t=list(unique(p for p in split(t) if max(max(q) for q in p[-2:])<12))
    return t


def one_t():
    # Removing the stem leaves a partition by three complete chords.
    return unique(sh for sh in split(chords(3))
                  if sum(x>=12 for q in sh for x in q)==2)


def radial(size):
    for t,ends in rays.items():
        for subset in combinations(ends,size):
            order=tuple(sorted(subset,key=lambda x:ray[t,x]))
            gaps=[(ray[t,x]-ray[t,order[i-1]])%24 for i,x in enumerate(order)]
            if max(gaps)>12 or (size==3 and max(gaps)==12):
                continue
            yield tuple(((t,) if gaps[i]<12 else ())+arc(D,order[i-1],x)
                        for i,x in enumerate(order))


def other_junctions():
    for n in (3,4,5):
        t=list(unique(radial(n)))
        for j in range(n,5):
            # The remaining chords can only have original tips as endpoints.
            t=list(unique(q for q in split(t)
                          if all(x<12 for x in set(q[-2]) & set(q[-1]))))
        yield from t


def emit(kind):
    groups={'chords':(lambda:chords(4),1477,1346),
            'stem':(one_t,21046,18789),
            'fan':(lambda:unique(other_junctions()),3878,3073)}
    make,full,survive=groups[kind]
    print(len(points))
    for x,y in points:
        print(*x,*y)
    stats=Counter()
    for i,sh in enumerate(make()):
        m=budget(sh)
        stats[m]+=1
        if m:
            print(i,len(sh),m)
            for q in sh:
                print(len(q),*q,*(ray[v,q[(j+1)%len(q)]] for j,v in enumerate(q)))
    print(kind,'corner budget distribution',sorted(stats.items()),file=sys.stderr)
    assert sum(stats.values())==full and full-stats[0]==survive


def select(stream,results):
    with open(results) as f:
        keep={int(line.split()[0]) for line in f}
    with open(stream) as f:
        n=int(next(f))
        print(n)
        for _ in range(n):
            print(next(f),end='')
        for line in f:
            i,k,m=map(int,line.split())
            block=line+''.join(next(f) for _ in range(k))
            if i in keep:
                print(block,end='')
                keep.remove(i)
    assert not keep


if __name__=='__main__':
    if sys.argv[1]=='select':
        select(*sys.argv[2:])
    else:
        emit(sys.argv[1])
