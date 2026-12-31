"""Exact local tests for U1, sections 3 and 4. Standard library, Python 3.10+.

Use rational rotations for open chains. They are NOT asserted to close
up as a regular n-gon. Every position in the two band fillings is exact.
The proof, not these tests, covers the regular-polygon parameters.
"""

from collections import defaultdict
from fractions import Fraction as Q
from itertools import pairwise


def walk(start, steps):
    x, y = start
    points = [start]
    for dx, dy in steps:
        x, y = x + dx, y + dy
        points.append((x, y))
    return points


def shift(path, dx, dy):
    return [(x + dx, y + dy) for x, y in path]


def polygon(points):
    out = []
    for p in points:
        if not out or p != out[-1]:
            out.append(p)
    if out[0] == out[-1]:
        out.pop()
    assert len(out) >= 3
    return out


def between(lower, upper):
    return polygon(lower + upper[::-1])


def box(x, y, w, h):
    assert w > 0 and h > 0
    return [(x, y), (x + w, y), (x + w, y + h), (x, y + h)]


def edges(path):
    return pairwise(path + path[:1])


def twice_area(path):
    return sum(x * v - y * u for (x, y), (u, v) in edges(path))


def check_sum(whole, parts):
    """Oriented boundary cancellation, including T-junctions.

    Split every line into intervals at all endpoints. On each open interval
    the signed multiplicity of parts minus whole must be zero. With simple
    CCW boundaries (established by monotonicity in U1) winding numbers then
    give multiplicity 1 inside and 0 outside the parent off the edges.
    """
    balance = defaultdict(int)
    for sign, path in [(-1, whole)] + [(1, part) for part in parts]:
        assert twice_area(path) > 0
        for (x, y), (u, v) in edges(path):
            assert (x, y) != (u, v)
            if x == u:
                line, start, end = (None, x), y, v
            else:
                slope = Q(v - y, u - x)
                line, start, end = (slope, y - slope * x), x, u
            balance[line, start] += sign
            balance[line, end] -= sign
    assert not any(balance.values())
    assert sum(map(twice_area, parts)) == twice_area(whole)


def chain(s, k):
    """u = 2 atan(1/k), directions j*u at j = 1-s, 3-s,...,s-1."""
    co, si = Q(k*k-1, k*k+1), Q(2*k, k*k+1)
    x, y = 2 * si, Q(0)
    half = [(x, y)]
    for j in range(1, s):
        x, y = co*x - si*y, si*x + co*y
        if j % 2 == 0:
            half.append((x, y))
    return [(x, -y) for x, y in half[:0:-1]] + half


def verify(s, t, k):
    v = chain(s, k)
    assert all(x > 0 for x, y in v)
    assert all(x*b > y*a for (x, y), (a, b) in pairwise(v))
    p = 2*((s-1)//6) + 1
    blocks = (v[:p], v[p:-p], v[-p:])
    A, B, C = (block[::-1] for block in blocks)
    origin = (Q(0), Q(0))
    big = between(walk(origin, v), walk(origin, v[::-1]))
    tile = between(walk(origin, A+B+C), walk(origin, C+B+A))
    small = []
    start = origin
    for block in blocks:
        lo, hi = walk(start, block), walk(start, block[::-1])
        if len(block) > 1:
            small.append(between(lo, hi))
        start = lo[-1]
    check_sum(big, [tile] + small)

    a, minus_h = walk(origin, A)[-1]
    b, zero = walk(origin, B)[-1]
    h = -minus_h
    assert a > 0 and b > 0 and zero == 0 and h > 0
    assert walk(origin, C)[-1] == (a, h)
    ell, H = a+b, 2*h*t
    e = (1-2*a-b)/2
    assert ell < Q(1, 6) and H < Q(1, 20)
    assert twice_area(tile) == 4*h*ell
    assert max(y for x, y in walk(origin, B)) < h

    # Material U and its two images.
    G = [(0, 0)] + walk((e+a, 0), B) + [(1, 0)]
    assert all(Q(1, 3) < x < Q(2, 3) for x, y in G[1:-1])
    low = between([(0, -2*H), (1, -2*H)], G)
    high = between(G, [(0, 2*H), (1, 2*H)])
    check_sum(box(0, -2*H, 1, 4*H), [low, high])

    # Material V. The right piece has to wrap exactly once at y=h.
    back = [(-x, -y) for x, y in reversed(A)]
    f = walk((e+a, 0), (back+C)*t)
    assert f[p] == (e, h) and f[-1] == (e+a, H)
    assert all(Q(1, 3) < x < Q(2, 3) for x, y in f)
    assert all(y < v for (_, y), (_, v) in pairwise(f))
    L = polygon([(0, 0)] + f + [(0, H)])
    R0 = polygon([(1-ell, 0), (1-ell, h)] + f[:p+1][::-1])
    R1 = polygon([(1-ell, h), (1-ell, H)] + f[p:][::-1])
    check_sum(box(0, 0, 1-ell, H), [L, R0, R1])
    pieces = [low, shift(high, 0, H), L,
              shift(R0, ell, H-h), shift(R1, ell, -h)]
    pieces += [shift(tile, e, (2*j+1)*h) for j in range(t)]
    check_sum(box(0, -2*H, 1, 5*H), pieces)

    # Independent boundary check of the two trapezoids and the preserved
    # part of R. The shears between rectangles are proved in section 4.2.
    D = Q(1, 3)
    T = (5-ell)*H
    fixed = box(0, 0, 2*D, T)
    tr1 = [(2*D, 0), (1-ell, 0), (1-ell, H), (2*D, 5*H)]
    tr2 = [(2*D, 5*H), (1-ell, H), (1, H), (1, 5*H)]
    target = [(0, 0), (1-ell, 0), (1-ell, H), (1, H), (1, 5*H), (0, 5*H)]
    check_sum(target, [fixed, box(0, T, D, ell*H),
                       box(D, T, D, ell*H), tr1, tr2])
    assert twice_area(tr1) == 2*(D-ell)*3*H
    assert twice_area(tr2) == (D+ell)*4*H
    lengths = (ell*H, ell*H, (D-ell)*3*H/D, (D+ell)*2*H/D)
    assert sum(lengths) == T
    clips = [fixed]
    y = 0
    for length in lengths:
        clips.append(box(2*D, y, D, length))
        y += length
    check_sum(box(0, 0, 1, T), clips)


if __name__ == "__main__":
    count = 0
    for s in [3, 5, 7, 9, 11, 13, 15, 17, 19, 23, 25, 27, 31, 41]:
        for t in [1, 2, 5, 13]:
            for k in [50*s+1, 101*s]:
                verify(s, t, k)
                count += 1
    print(f"{count} exact rational open-chain configurations passed")
