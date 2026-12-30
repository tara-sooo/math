"""Enumerate paired strips. All plane coordinates are exact.
See the README for the sharp-gap rule and the separate stacked case.
"""
from functools import lru_cache
from itertools import product
from strips import (Q,Z,DIR,CUT,AREA,Tile,angle,orientations,eligible,copies,find_gap)


class R(Q):
    def radicand(self):
        return 5


# For the pentagon scale x by 4/s and y by 4/t. Length codes are
# doubled, so multiply by a direction vector and divide by two.
O,E,L = R(0),R(2),R(1,1)
X = (R(4),L,R(-1,1),R(1,-1),-L,R(-4),-L,R(1,-1),R(-1,1),L)
Y = (O,R(-2,2),R(4),R(4),R(-2,2),O,R(2,-2),R(-4),R(-4),R(2,-2))
P_DIR = tuple(zip(X,Y))
P_CUT = (((0,L),(3,E),(5,E),(7,E)), ((0,E),(2,E),(6,L)))


def normalize(x,p):
    while (-x).positive():
        x += p
    while not (p-x).positive():
        x -= p
    return x


def poles(a,b,p,area):
    # For the first vertex of a, try all possible partners in b.
    # Return twice an inversion center. Vertical translation is forbidden.
    u,v = a.points[0]
    for x,y in b.points:
        if p*(v+y) == area and all(
                (u+x-i,v+y-j) in b.points for i,j in a.points):
            yield normalize(u+x,p),v+y


def opposite(a,axis,turn):
    h,w = axis
    return Tile(a.label,tuple((h-x,w-y) for x,y in a.points),
                tuple((d+turn//2)%turn for d in a.directions))


def enumerate_rows(pentagon,pent_cut=P_CUT):
    if pentagon:
        zero,area,cut,directions,divisor = O,R(40,8),pent_cut,P_DIR,2
    else:
        zero,area,cut,directions,divisor = Z,AREA*2,CUT,DIR,1
    turn = len(directions)
    labels = range(len(cut))
    edges = [{zero}|{length for d,length in cycle} for cycle in cut]*2
    periods = {sum(s,zero)*2 for s in product(*edges)}
    if pentagon:
        periods = {p for p in periods if p.positive() and not (p-R(10,2)).positive()}
    else:
        periods = {p for p in periods if not (Q(24)-p*5).positive()
                   and not (p-Q(12,4)).positive()}

    def neighbors(t,p):
        # The short edge of an extra pentagon cut permits trials at
        # period s/phi, smaller than the original lower bound.
        if pentagon and len(cut)==3:
            return tuple(t.moved(p*j) for j in range(-3,4))
        return copies(t,p)

    @lru_cache(None)
    def options(i,d,n):
        return tuple(dict.fromkeys(t for t in orientations(i,d,cut,directions,divisor)
                                   if angle(t,0,turn)<=n))

    def put(tile,placed):
        return eligible(tile,p,placed,area,directions)

    def search(ts,placed,axis):
        if len(ts) == 2*len(cut):
            assert axis is not None
            key = tuple(sorted((t.label,tuple(sorted(t.points))) for t in ts))
            found[key] = ts,axis
            return
        gap = find_gap(ts,p,placed,area,directions)
        if gap is None:
            if pentagon and len(cut)==3:
                # An unresolved slide can only be relevant at these periods.
                assert p in (R(4),R(2,2))
                stacked.add(tuple(sorted((t.label,tuple(sorted(t.points))) for t in ts)))
            elif pentagon:
                # The two copies of one type have already been used.
                # One touches the lower rim but neither touches the upper.
                assert len(ts)==2 and ts[0].label==ts[1].label
                assert all(p*y!=area for a in ts for x,y in a.points)
            else:
                # All four types exactly fill the lower half by area.
                # The upper half must be the half-turned copy. The free
                # horizontal slide is handled by the PT computation.
                assert len(ts)==4 and {t.label for t in ts} == set(labels)
                assert all(not (p*y*2-area).positive() for a in ts for x,y in a.points)
                stacked.add(tuple(sorted((t.label,tuple(sorted(t.points))) for t in ts)))
            return
        z,d,n = gap
        for i in labels:
            f = next((t for t in ts if t.label==i),None)
            if f is not None and axis is not None:
                continue
            for opt in options(i,d,n):
                b = put(opt.moved(*z),placed)
                if b is None:
                    continue
                attached = placed+neighbors(b,p)
                if axis is not None:
                    r = put(opposite(b,axis,turn),attached)
                    if r is not None:
                        search(ts+(b,r),attached+neighbors(r,p),axis)
                elif f is None:
                    search(ts+(b,),attached,None)
                else:
                    # First repeated label fixes the half-turn. Insert
                    # all other partners immediately, testing collisions.
                    for ab in poles(f,b,p,area):
                        tmp,pp = ts+(b,),attached
                        for t in ts:
                            if t.label == i:
                                continue
                            r = put(opposite(t,ab,turn),pp)
                            if r is None:
                                break
                            tmp,pp = tmp+(r,),pp+neighbors(r,p)
                        else:
                            search(tmp,pp,ab)

    for p in sorted(periods):
        found,stacked = {},set()
        for i in labels:
            for opt in options(i,0,turn//2):
                t = put(opt,())
                if t is not None:
                    search((t,),neighbors(t,p),None)
        if found or stacked:
            yield p,list(found.values()),len(stacked)


if __name__ == '__main__':
    for flag in (True,False):
        for p,rows,n in enumerate_rows(flag):
            print(5 if flag else 12,p,len(rows),n,flush=True)
