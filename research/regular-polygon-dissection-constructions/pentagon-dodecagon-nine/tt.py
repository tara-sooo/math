"""Strict interior lower bounds on the two half-turn overlays."""
from collections import Counter
from itertools import product
from count import ROOT5,S,T,box,measured,axes,projection
from turns import enumerate_rows,normalize


def rows(pent,pent_cut=None):
    # Center each strip at a half-turn pole. Remove only identical tilings
    # at that pole, using doubled abscissas to avoid division in the ring.
    def xy(q):
        if pent:
            return (q.a+q.b*ROOT5)*S/4
        return measured(q)

    def yy(q):
        if pent:
            return (q.a+q.b*ROOT5)*T/4
        return measured(q)

    source=enumerate_rows(pent) if pent_cut is None else enumerate_rows(pent,pent_cut)
    for p,rr,stacked in source:
        unique = set()
        for ts,(h,w) in rr:
            key = []
            for t in ts:
                u = t.points[0][0]
                for x,y in t.points:
                    if (u-x).positive():
                        u = x
                shift = normalize(u*2-h,p*2)-u*2
                key.append((t.label,tuple(sorted((x*2+shift,y) for x,y in t.points))))
            key = tuple(sorted(key))
            if key in unique:
                continue
            unique.add(key)
            yield xy(p)/2,tuple(tuple((xy(x)/2,yy(y)-yy(w)/2) for x,y in pts)
                                 for j,pts in key)


def active(shape,offset,matrix,limit):
    k,tiles = shape
    # Each normalized tile starts in [0,2k) and has diameter < 4k.
    # k > 1/2 for every row. The overlap has |x|,|u| < 5.
    assert (k*2-1).lo>0 and (5-k*2).lo>0
    for t in tiles:
        for j in range(-9,10):
            shift = (4*j+offset)*k/2
            if min((x+shift-5).lo for x,y in t)>0 or max((x+shift+5).hi for x,y in t)<0:
                continue
            q = tuple((x+shift,y) for x,y in t)
            c,l = matrix
            z = tuple((c*x+l*y,l*x-c*y) for x,y in q)
            if max((y+limit).hi for x,y in z)<=0 or min((y-limit).lo for x,y in z)>=0:
                continue
            yield q,z


def positive(a,b):
    for p in [a,b]:
        for n in axes(p):
            lo,hi = projection(a,n)
            left,right = projection(b,n)
            if hi.lo<=left.hi or right.lo<=lo.hi:
                return False
    return True


def ranges(polys):
    return [(q,min(x.lo for x,y in q),max(x.hi for x,y in q),
             min(y.lo for x,y in q),max(y.hi for x,y in q)) for q in polys]


def check(a,b,m,stats):
    l = box(3)/(a[0]*b[0]*m)
    if (l-1).lo>0:
        return
    cc = (1-l*l).root()
    for c in (cc,-cc):
        z = (c,l)
        red,blue = [],[]
        for i in [0,1]:
            red.append(ranges(q for t,q in active(a,2*i-m,z,box(3)/(b[0]*2))))
            blue.append(ranges(t for t,q in active(b,2*i-m,z,box(3)/(a[0]*2))))
        for aa,bb in product(red,blue):
            count = sum(positive(u,v) for u,x,y,g,h in aa for v,a0,b0,c0,d0 in bb
                        if y>a0 and b0>x and h>c0 and d0>g)
            # One selected cell per orbit of size m. A missed strict sign
            # can only reduce this lower bound.
            stats[(count+m-1)//m] += 1


def main():
    a,b = list(rows(True)),list(rows(False))
    print('Distinct centered rows:',len(a),len(b),flush=True)
    for m in (1,2):
        dist = Counter()
        for u,v in product(a,b):
            check(u,v,m,dist)
        print('TT'+str(m),'tested:',sum(dist.values()),'lower bound:',min(dist),flush=True)
        assert min(dist)>=10


if __name__ == '__main__':
    main()
