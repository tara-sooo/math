"""Convex pentagon cuts along original diagonals, with two or three parts.

The T search only needs a superset of feasible periods. At the exceptional
period there is no unanchored prefix, so we can also test every overlay.
"""
from collections import Counter
from itertools import product

import tt
from count import S, ROOT5, box, measured, sweep, Q
from strips import orientations, angle, eligible, find_gap, all_strips
from turns import O, E, L, R, P_DIR, P_CUT, enumerate_rows
from rosette import overlap_intervals

N=R(-1,1)  # doubled reciprocal golden ratio
TRI=(((0,E),(3,L),(7,L)),P_CUT[1],P_CUT[1])
CAP=(P_CUT[0], ((9,E),(3,N),(5,N)), ((1,E),(5,E),(8,N)))
BASE=(P_CUT[1], ((0,N),(3,E),(7,E)), ((0,E),(3,E),(5,E),(8,E)))
SHORT=(R(4),R(2,2))
EXTRA=R(0,4)
LONG=R(10,2)


def test_translation(cut,p):
    area=R(20,4)

    def search(ts,placed):
        assert len(ts)<3, "found a translation strip"
        gap=find_gap(ts,p,placed,area,P_DIR) if ts else ((O,O),0,5)
        if gap is None:
            # The placed pieces must fill the entire lower band.
            high=O
            twice=O
            for t in ts:
                for j,(x,y) in enumerate(t.points):
                    if (y-high).positive():
                        high=y
                    a,b=t.points[j-1]
                    twice+=a*y-b*x
            assert p*high*2==twice
            rem=[q for i,q in enumerate(cut) if all(t.label!=i for t in ts)]
            if len(rem)==1:
                assert len(rem[0])==3
            else:
                assert cut==BASE and len(ts)==1 and ts[0].label==2
                assert p==R(4) and high==R(4)
            return
        z,d,n=gap
        for i in range(3):
            if any(t.label==i for t in ts):
                continue
            for t in set(orientations(i,d,cut,P_DIR,2)):
                if angle(t,0,10)>n:
                    continue
                b=eligible(t.moved(*z),p,placed,area,P_DIR)
                if b is not None:
                    search(ts+[b],placed+tuple(b.moved(p*j) for j in range(-3,4)))
    search([],())


def periods():
    for cut in (TRI,CAP,BASE):
        edges=[{O}|{l for d,l in q} for q in cut]
        for p in {sum(v,O)*2 for v in product(*edges)}:
            if p.positive() and not (p-R(5,1)).positive():
                test_translation(cut,p)
    print('No pentagon P period for the three cuts.')
    for name,cut in [('diagonal',P_CUT),('triangulation',TRI),('cap',CAP),('base',BASE)]:
        found=set()
        for p,rows,layers in enumerate_rows(True,cut):
            assert not layers or p in SHORT
            found.add(p)
            print(name,'period in s/4',p,'rows',len(rows),'free prefixes',layers)
        assert found=={*SHORT,LONG}|({EXTRA} if cut==CAP else set())


def pt(red):
    scores=Counter()
    for p,rows in all_strips():
        if not rows:
            continue
        period=measured(p)
        for h,ts in red:
            sine=box(3)/(period*h)
            if (sine-1).lo>0:
                continue
            assert p==Q(6,2)
            assert (period-2).lo>0 and (box(4)-h-period/2).lo>0
            assert (h-1).lo>0
            for tilt in (-1,1):
                c=tilt*(1-sine*sine).root()
                tiles=[]
                for t in ts:
                    assert min((x+1).lo for x,y in t)>0 and max((x-6*h).hi for x,y in t)<0
                    for n in range(-6,7):
                        a=tuple((c*(x+h*(2*n))+sine*y,sine*(x+h*(2*n))-c*y)
                                for x,y in t)
                        if max(b.hi for _,b in a)>0 and min((b-box(3)/period).lo for _,b in a)<0:
                            tiles.append(a)
                for row in rows:
                    data=[]
                    for u in row:
                        t=tuple((measured(x),measured(y)) for x,y in u.points)
                        for i,a in enumerate(tiles):
                            # Use only sufficient open intervals in both slots.
                            for m,v in overlap_intervals(a,t,period):
                                data.append(((u.label,i,m),v,v))
                    scores[min(x for x,y,z in sweep(data))]+=1
    return scores


if __name__=='__main__':
    periods()
    red=[r for r in tt.rows(True,CAP) if (r[0]*2-S*ROOT5).lo<=0<=(r[0]*2-S*ROOT5).hi]
    assert len(red)==6
    scores=pt(red)
    print('PT at extra period',sorted(scores.items()),flush=True)
    assert sum(scores.values())==48 and min(scores)==12
    scores=Counter()
    for u,v in product(red,tt.rows(False)):
        tt.check(u,v,2,scores)
    print('TT2 at extra period',sorted(scores.items()),flush=True)
    assert sum(scores.values())==912 and min(scores)==13
