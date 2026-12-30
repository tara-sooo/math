"""Exact lower bounds and attaining witnesses for every enumerated row.

Only integers and rational arithmetic. Each phase set for a positive-area
intersection is sandwiched between rational open intervals. The two cases
requiring simultaneous tangency for the minimum are checked separately.
"""
from fractions import Fraction as F
from math import isqrt
from typing import NamedTuple
from strips import all_strips, Q

SCALE = 10**32


class Box(NamedTuple):
    lo: int
    hi: int

    def __neg__(self):
        return Box(-self.hi,-self.lo)

    def __add__(self,y):
        y = box(y)
        return Box(self.lo+y.lo,self.hi+y.hi)

    __radd__ = __add__

    def __sub__(self,y):
        return self + (-y)

    def __rsub__(self,y):
        return (-self) + y

    def __mul__(self,y):
        y = box(y)
        z = (self.lo*y.lo,self.lo*y.hi,self.hi*y.lo,self.hi*y.hi)
        return Box(min(z)//SCALE, -(-max(z)//SCALE))

    __rmul__ = __mul__

    def __truediv__(self,y):
        y = box(y)
        assert y.lo > 0
        return self * Box(SCALE**2//y.hi,-(-SCALE**2//y.lo))

    def root(self):
        assert self.lo >= 0
        return Box(isqrt(self.lo*SCALE),isqrt(self.hi*SCALE)+1)


def box(x):
    if isinstance(x,Box):
        return x
    assert type(x) is int
    return Box(x*SCALE,x*SCALE)


def measured(q):
    return (q.a+q.b*ROOT3)*D/2


ROOT3, ROOT5 = box(3).root(), box(5).root()
D = (2-ROOT3).root()
S = (12*(5-2*ROOT5).root()/5).root()
PHI = (1+ROOT5)/2
T = S*((5+ROOT5)/8).root()
K = S*(5+ROOT5)/4
A = S*(ROOT5-1)/8
Y, U, V = T/2, S/2-A, S/2+A
CAP = ((-V,-Y),(U,-Y),(V,Y))
BASE = ((U,-Y),(K+A,-Y),(K-A,Y),(V,Y))
assert (K*T-3).lo <= 0 <= (K*T-3).hi
assert (K-2).lo > 0 and (3-K).lo > 0
assert (5*(6+3*ROOT3)-12*(K/D)).lo > 0  # period/side > 12/5
assert (box(3)/((3+ROOT3)*D)-PHI*S/2).lo > 0


def axes(poly):
    return tuple((y-v,u-x) for (x,y),(u,v) in zip(poly,poly[1:]+poly[:1]))


def projection(poly,n):
    a,b = n
    h = [x*a+y*b for x,y in poly]
    return (Box(min(z.lo for z in h),min(z.hi for z in h)),
            Box(max(z.lo for z in h),max(z.hi for z in h)))


def restrict(slacks,bound):
    # Each true condition is a + b*phase > 0. On [0,1], lower
    # bounds suffice and upper bounds are necessary.
    low, high = F(-1),F(2)
    for a,b in slacks:
        u,v = a[bound],b[bound]
        if v > 0:
            low = max(low,F(-u,v))
        elif v < 0:
            high = min(high,F(-u,v))
        elif u <= 0:
            return None
        if low >= high or high <= 0 or low >= 1:
            return None
    return low,high


def frame(period,tilt):
    p = measured(period)
    w = box(3)/p
    l = w/K
    c = tilt*(1-l*l).root()
    assert (p-1).lo > 0 and (3-p).lo > 0
    return p,w,l,c


def red_tiles():
    assert all((3-x).lo > 0 and (3+x).lo > 0 for x,y in CAP+BASE)
    for j in [-1,0,1]:
        for sign in [1,-1]:
            for name,shape in [('B',BASE),('C',CAP)]:
                yield (name,sign,j), tuple((2*j*K+sign*x,sign*y) for x,y in shape)


def pairs(period,row,tilt):
    p,w,l,c = frame(period,tilt)
    # In the common region |x|, |u| <= K+p/2 < 9/2.
    # |j| >= 2 would give |x| > 5. A normalized blue tile has u
    # in [0,3p), so |m| >= 9 cannot contribute for phase in [0,1].
    for label,xy in red_tiles():
        a = tuple((c*x+l*y,l*x-c*y) for x,y in xy)
        if max(v.hi for u,v in a) <= 0 or min(v.lo for u,v in a) >= w.hi:
            continue
        for tile in row:
            b = tuple((measured(x),measured(y)) for x,y in tile.points)
            data = []
            for n in axes(a)+axes(b):
                mn,mx = projection(a,n)
                lo,hi = projection(b,n)
                speed = p*n[0]
                data.extend([(mx-lo,-speed),(hi-mn,speed)])
            for m in range(-8,9):
                slacks = [(z+m*r,r) for z,r in data]
                outer = restrict(slacks,1)
                if outer:
                    yield label+(tile.label,m),restrict(slacks,0),outer


def sweep(data,extra=()):
    # Include all events themselves, not just the open gaps.
    events = {F(0),F(1),*extra}
    for _,inner,outer in data:
        for interval in [inner,outer]:
            if interval:
                events.update(t for t in interval if 0 < t < 1)
    xs = sorted(events)
    for t in xs + [(a+b)/2 for a,b in zip(xs,xs[1:])]:
        lower = sum(bool(r and r[0] < t < r[1]) for key,r,s in data)
        upper = sum(s[0] < t < s[1] for key,r,s in data)
        yield lower,upper,t


def tangency(period,row,i):
    """Two inactive pairs at one exactly specified phase (see README)."""
    assert period == Q(2,2)
    p,w,l,c = frame(period,-1)
    tiles = {t.label:t.points for t in row}
    if i == 6:
        # y = l*u - c*v. The contacts differ by -p in u and
        # thus by -2Y in y, an exact identity, even inside the boxes.
        x,y = tiles[0][3]
        assert tiles[2][1] == (x+period,y)
        a,b,target = l,-c,Y
        cases = [(0,3,1),(2,1,-1)]
        inactive = {('B',1,0,0,-1),('B',1,0,2,-3)}
    else:
        assert i == 1
        # The diagonal V*y - Y*x = 0 supports both caps.
        x,y = tiles[0][0]
        assert tiles[2][5] == (x,y)
        a,b,target = V*l-Y*c,-V*c-Y*l,box(0)
        cases = [(0,0,-1),(2,5,1)]
        inactive = {('C',1,0,2,-1),('C',-1,0,0,-1)}
    for j,k,side in cases:
        u,v = tiles[j][k]
        for h,(xx,yy) in enumerate(tiles[j]):
            if h != k:
                assert (side*(a*measured(xx-u)+b*measured(yy-v))).lo > 0
    phase = (target-a*(measured(x)-p)-b*measured(y))/(a*p)
    assert 0 < phase.lo <= phase.hi < SCALE
    if i == 6:
        xx = c*(measured(x)-p+p*phase)+l*measured(y)
        assert (xx-V).lo > 0 and (K-A-xx).lo > 0
        assert (xx-c*p-U).lo > 0 and (K+A-xx+c*p).lo > 0
    return phase,inactive


def main():
    total = 0
    results = []
    print("period/side    row  tilt    minimum   witness phase")
    for period,rows in all_strips():
        total += 1
        for i,row in enumerate(rows):
            for tilt in [1,-1]:
                data = list(pairs(period,row,tilt))
                scores = list(sweep(data))
                lower = min(x for x,y,t in scores)
                upper = min(y for x,y,t in scores)
                if lower == upper:
                    t = next(v for d in range(1,201) for h in range(d)
                             for v in [F(h,d)] if sum(r[0] < v < r[1]
                             for k,q,r in data) == upper)
                else:
                    assert tilt == -1
                    phase,excluded = tangency(period,row,i)
                    left,right = F(phase.lo,SCALE),F(phase.hi,SCALE)
                    possible = {k for k,q,r in data if r[0] < right and left < r[1]}
                    assert excluded <= possible and len(possible-excluded) == lower
                    if i == 6:
                        # Prove isolation by interpolation to both contacts.
                        a,b = F(57049,100000),F(57050,100000)
                        assert a < left <= right < b
                        assert sum(bool(q and q[0] < a and b < q[1])
                                   for k,q,r in data if k not in excluded) >= lower
                        for t0 in [a,b]:
                            assert any(q and q[0] < t0 < q[1] for k,q,r in data
                                       if k in excluded)
                        assert all(x > lower for x,y,v in sweep(data,[a,b])
                                   if v <= a or v >= b)
                    t = 'contact '+str(i)
                results.append(lower)
                print(f"{period.a//2}+sqrt(3)       {i}    {tilt:+}        {lower}       {t}")
    print("candidate periods:",total,"cases:",len(results),"minimum:",min(results))
    assert total == 14 and len(results) == 24 and min(results) == 10


if __name__ == '__main__':
    main()
