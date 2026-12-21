"""Integer certificate for triangle vs a convex body between two circles.

Run with Python 3 and NumPy, without -O. Coordinates (x,y) mean
x + i sqrt(3) y. See triangle_twenty.md for the covering and error proof.
The bit intersections adapt Round 34's check_triangle_regular_uniform_rank_two.
"""
from fractions import Fraction as F
from functools import lru_cache
from itertools import product
from math import factorial, isqrt
import numpy as np

D = 10**6
RAD = 1548800
DR = 6500
GAP = 12400
V = ((F(1), F(0)), (F(-1, 2), F(1, 2)), (F(-1, 2), F(-1, 2)))
# Upper endpoints in milliradians, upper rates in hundredths.
RATES = ((250, 131), (300, 137), (350, 144), (400, 153), (450, 164),
         (500, 178), (550, 199), (600, 228), (650, 266), (680, 295))
CAP = 326
COARSE = ((8, 0),)
FINE = tuple(product((-3, 23), (-10, 10)))


def constants():
    lo, hi = F("3.14159"), F("3.14160")
    sl, sh = F("1.73205"), F("1.73206")
    assert sl**2 < 3 < sh**2
    x = hi/10
    assert 4*lo/(3*sh)*(1-x*x/6+x**4/120-x**6/5040) > F(RAD-DR, D)**2
    assert 4*hi/(3*sl) < F(RAD+DR, D)**2
    assert (hi/20)**2/2 < F(GAP, D)
    assert F(RAD-DR, D)*sl > F("2.671")
    assert 3*GAP*CAP < 2*61000*100
    floor_radius = 1 - F(GAP, D)

    def rate_upper(z):
        if z <= 0:
            return 0
        s = sum((-1)**i*z**(2*i+1)/factorial(2*i+1) for i in range(7))
        square = (s/floor_radius)**2/(floor_radius**2-s*s)
        assert square > 0
        return F(isqrt(int(square*10**12))+1, 10**6)

    for end, bound in RATES:
        t = F(end, 1000)
        assert rate_upper(hi/6 + t) + rate_upper(hi/6 - t) < F(bound, 100)
    u = 1 - F("0.3355")**2
    assert u < (F(CAP, 100)*floor_radius)**2*(floor_radius**2-u)
    z = F("1.229")
    assert sum((-1)**i*z**(2*i)/factorial(2*i) for i in range(7)) < F("0.3355")
    assert F("0.384")/(1-F("0.384")**2/2) < sl/4


def mul(z, w):
    return z[0]*w[0]-3*z[1]*w[1], z[0]*w[1]+z[1]*w[0]


def norm2(x, y):
    return x*x + 3*y*y


def twice_margin(x, y):
    return np.minimum(RAD+2*x, np.minimum(RAD-x+3*y, RAD-x-3*y))


def bits(test):
    return int.from_bytes(np.packbits(test, bitorder="little"), "little")


def probes(q):
    n = {48: 12, 144: 18, 432: 32, 1296: 48}[q]
    x, y = np.meshgrid(np.arange(-n, 2*n, dtype=np.int64)*D//n,
                       np.arange(-n, n+1, dtype=np.int64)*D//n)
    src = twice_margin(x, y) > 6800
    tgt = norm2(x, y) < (D-GAP)**2
    return (x[src], y[src]), (x[tgt], y[tgt])


def label(i, sign, h, radius, bx, by):
    u = ((1-3*h*h)/(1+3*h*h), 2*h/(1+3*h*h))
    delta = (F(radius*bx, 40*D), F(radius*by*57735, 40*D*100000))
    apex = mul(mul(V[i], u), (delta[0]-u[0], delta[1]-u[1]))
    g = u if sign > 0 else mul(mul(V[i], V[i]), u)
    return (tuple(v*D//1 for v in (*apex, -g[0], -g[1])) +
            (int(RAD*V[i][0]), int(RAD*V[i][1]), sign))


def forward(st, x, y):
    bx, by, a, b, vx, vy, s = st
    u, v = x-vx, s*(y-vy)
    return bx+(a*u-3*b*v)//D, by+(a*v+b*u)//D


def inverse(st, x, y):
    bx, by, a, b, vx, vy, s = st
    u, v = x-bx, y-by
    return vx+(a*u+3*b*v)//D, vy+s*((a*v-b*u)//D)


def stage(q, signs, inputs, fine=False):
    arm = 42 if fine else 70
    boxes = FINE if fine else COARSE
    src, tgt = probes(q)
    jmp = (1740000+q-1)//q
    err = 2*jmp+100

    @lru_cache(None)
    def budget(index):
        angle = (1733*(2*abs(index)+1)+q-1)//q + 61
        return next((w for end, w in RATES if angle <= end), CAP)

    @lru_cache(None)
    def slot(i, cell, r):
        index, bx, by = cell
        b = err + (arm*r+99)//100
        a = b - jmp + DR
        st = label(i, signs[i], F(index, q), r, bx, by)
        p, z = forward(st, *src), inverse(st, *tgt)
        # Data for the two directed cover tests and both possible roots.
        return (st, p, z, bits(norm2(*p) > (D+a)**2),
                bits(twice_margin(*z) < -2*b),
                bits(norm2(*p) < (D-a-GAP)**2), bits(twice_margin(*z) > 2*b))

    @lru_cache(None)
    def edge(i, j, ci, cj, r):
        c = 2*err+(2*arm*r+99)//100+DR
        first, other = slot(i, ci, r), slot(j, cj, r)
        return (bits(twice_margin(*inverse(other[0], *first[1])) < -2*c),
                bits(norm2(*forward(other[0], *first[2])) > (D+c+DR-jmp)**2))

    def decision(t, r):
        k = [slot(i, t[i], r) for i in range(3)]
        if k[0][3] & k[1][3] & k[2][3]:
            return 0
        if k[0][4] & k[1][4] & k[2][4]:
            return 1
        p, z = [], []
        for i in range(3):
            j, l = (i+1) % 3, (i+2) % 3
            a, b = edge(i, j, t[i], t[j], r), edge(i, l, t[i], t[l], r)
            p.append(k[i][5] & a[0] & b[0])
            z.append(k[i][6] & a[1] & b[1])
        if (p[0] & p[1]) | (p[1] & p[2]) | (p[2] & p[0]):
            return 2
        if (z[0] & z[1]) | (z[1] & z[2]) | (z[2] & z[0]):
            return 3
        return 4

    remaining, counts = [], [0]*5
    for coords in inputs:
        r = ((sum(budget(i) for i in coords)*124+2999)//3000)*3000
        for sub in product(boxes, repeat=3):
            result = decision([(i, *p) for i, p in zip(coords, sub)], r)
            counts[result] += 1
            if result == 4:
                remaining.append(coords)
    slot.cache_clear()
    edge.cache_clear()
    print(signs, q, "fine" if fine else "coarse", counts, flush=True)
    return remaining


def children(parents, q):
    for t in parents:
        for offsets in product((-1, 0, 1), repeat=3):
            cell = tuple(3*a+b for a, b in zip(t, offsets))
            if all(abs(j) <= q//4 for j in cell):
                yield cell


def run(signs):
    inputs = product(range(-12, 13), repeat=3)
    for q in (48, 144, 432, 1296):
        left = stage(q, signs, inputs)
        if not left:
            return
        inputs = children(left, q*3)
    last = stage(1296, signs, left, fine=True)
    if last:
        raise RuntimeError(("unresolved", signs, last[:4]))


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Constant verification requires assertions")
    constants()
    for sig in ((1, 1, 1), (-1, 1, 1), (-1, -1, 1), (-1, -1, -1)):
        run(sig)
    print("All cells excluded.")
