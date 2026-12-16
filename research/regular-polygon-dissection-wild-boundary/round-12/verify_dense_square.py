#!/usr/bin/env python3
"""Exact algebra checks for triple_slit_dense.md, Section 2.

Standard library only. Coordinates lie in Q(sqrt(2),sqrt(3)); every comparison
uses rational square-root enclosures, not floating point. The slit topology,
the countable patch variant, and the lattice argument are paper proofs.
"""
from dataclasses import dataclass
from fractions import Fraction as F
from math import isqrt


@dataclass(frozen=True)
class K:
    a: tuple

    @staticmethod
    def lift(v):
        return v if isinstance(v, K) else K((F(v), F(0), F(0), F(0)))

    def __add__(self, b):
        return K(tuple(x + y for x, y in zip(self.a, K.lift(b).a)))

    __radd__ = __add__

    def __neg__(self):
        return K(tuple(-x for x in self.a))

    def __sub__(self, b):
        return self + -K.lift(b)

    def __rsub__(self, b):
        return K.lift(b) + -self

    def __mul__(self, b):
        c = [F(0)] * 4
        for i, a in enumerate(self.a):
            for j, x in enumerate(K.lift(b).a):
                both = i & j
                c[i ^ j] += a * x * (2 if both & 1 else 1) * (3 if both & 2 else 1)
        return K(tuple(c))

    __rmul__ = __mul__

    def __truediv__(self, b):
        return self * (1 / F(b))

    def positive(self):
        assert self != K.lift(0)
        for bits in (16, 32, 64, 128, 256):
            q = 1 << bits
            lo = hi = self.a[0]
            for c, n in zip(self.a[1:], (2, 3, 6)):
                k = isqrt(n * q * q)
                a, b = c * F(k, q), c * F(k + 1, q)
                lo += min(a, b)
                hi += max(a, b)
            if lo > 0:
                return True
            if hi < 0:
                return False
        raise AssertionError("inconclusive exact interval sign")


Z, O = K.lift(0), K.lift(1)
r2 = K((F(0), F(1), F(0), F(0)))
r3 = K((F(0), F(0), F(1), F(0)))
r6 = r2 * r3


def plus(a, b):
    return tuple(x + y for x, y in zip(a, b))


def minus(a, b):
    return tuple(x - y for x, y in zip(a, b))


def scale(a, k):
    return tuple(k * x for x in a)


def dot(a, b):
    return sum(x * y for x, y in zip(a, b))


def rot(c, s, p):
    x, y = p
    return (c * x - s * y, s * x + c * y)


def about(c, s, center, p):
    return plus(center, rot(c, s, minus(p, center)))


def orbit(fn, p, n):
    out = [p]
    for _ in range(n - 1):
        out.append(fn(out[-1]))
    assert fn(out[-1]) == p
    assert len(set(out)) == n
    return out


a = (r6 + r2) / 4
s15 = (r6 - r2) / 4
L = 2 * s15
ell = L / 4
apothem_b = r3 * ell / 2
cA = (Z, a)
c30, s30 = r3 / 2, O / 2
nA = orbit(lambda p: rot(c30, s30, p), (Z, -O), 12)
Averts = orbit(lambda p: about(c30, s30, cA, p), (s15, Z), 12)
assert all(dot(minus(p, cA), minus(p, cA)) == O for p in Averts)
for n in nA:
    slacks = [a - dot(minus(p, cA), n) for p in Averts]
    assert slacks.count(Z) == 2 and all(v == Z or v.positive() for v in slacks)
assert sum(p[1] == Z for p in Averts) == 2
assert all((p[0] + 5).positive() and (5 - p[0]).positive() and
           (10 - p[1]).positive() for p in Averts)

n = nA[4]
t = rot(Z, O, n)
m = plus(cA, scale(n, a))
cB = plus(m, scale(n, apothem_b))
p = plus(m, scale(t, ell / 2))
other = minus(m, scale(t, ell / 2))
c60, s60 = O / 2, r3 / 2
nB = orbit(lambda p: rot(c60, s60, p), scale(n, -O), 6)
Bverts = orbit(lambda z: about(c60, s60, cB, z), p, 6)
assert set(z for z in Bverts if dot(minus(z, m), n) == Z) == {p, other}
assert all(dot(minus(z, m), n) == Z or dot(minus(z, m), n).positive() for z in Bverts)
assert all((z[0] + 5).positive() and (5 - z[0]).positive() and
           z[1].positive() and (10 - z[1]).positive() for z in Bverts)
assert (L - ell).positive()
print("exact base geometry: 12-, 6-vertex base pieces A,B, one strict contact subsegment")
g = lambda z: about(Z, O, cA, z)
gi = lambda z: about(Z, -O, cA, z)
h = lambda z: about(-O / 2, r3 / 2, cB, z)
hi = lambda z: about(-O / 2, -r3 / 2, cB, z)
assert {g(z) for z in Averts} == set(Averts)
assert {h(z) for z in Bverts} == set(Bverts)
g_orbit, h_orbit = orbit(g, p, 4), orbit(h, p, 3)
assert set(g_orbit) & set(h_orbit) == {p} and other not in h_orbit
centers = g_orbit + h_orbit[1:]
eps = F(1, 4096)
for i, z in enumerate(centers):
    assert (z[0] + 5 - eps).positive() and (5 - z[0] - eps).positive()
    assert (z[1] - eps).positive() and (10 - z[1] - eps).positive()
    for q in centers[:i]:
        assert (dot(minus(z, q), minus(z, q)) - 4 * eps * eps).positive()
for j, z in zip((4, 7, 10, 1), g_orbit):
    for k, nn in enumerate(nA):
        q = a - dot(minus(z, cA), nn)
        assert q == Z if j == k else (q - eps).positive()
    if j != 4:
        assert (-dot(minus(z, m), n) - eps).positive()
for k, z in enumerate(h_orbit):
    vals = [apothem_b - dot(minus(z, cB), nn) for nn in nB]
    assert vals.count(Z) == 2 and all(v == Z or (v - eps).positive() for v in vals)
    if k:
        assert (dot(minus(z, m), n) - eps).positive()
print("exact cut clearance: six pairwise disjoint interior disks, radius 1/4096")
print("exact side/vertex fans: central 3-label, each satellite 2-label")
comm = lambda z: g(h(gi(hi(z))))
v = comm((Z, Z))
assert dot(v, v).positive()
for q in ((O, Z), (Z, O)):
    assert minus(comm(q), q) == v
w = lambda z: h(gi(z))  # its linear part has angle 120 - 90 = 30 degrees
for q in ((O, Z), (Z, O)):
    assert minus(w(q), w((Z, Z))) == rot(c30, s30, q)
assert 2 * c30 == r3  # irrational rank-two lattice trace obstruction
print("exact relative group: nonzero commutator translation and 30-degree linear part")
print("all exact algebraic regression assertions passed")
