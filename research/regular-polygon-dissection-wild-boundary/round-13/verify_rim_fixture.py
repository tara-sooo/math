#!/usr/bin/env python3
"""Exact affine/clearance regression for rim_triple_slit_dense.md.

All comparisons in Q(sqrt(3)) use rational squares. This verifies the
base fan, the six chart windows and the affine group calculation, not
the non-LC/regular-cover proof for the half-ellipse substitution.
"""
from dataclasses import dataclass
from fractions import Fraction as F


@dataclass(frozen=True)
class Q3:
    a: F
    b: F = F(0)

    @staticmethod
    def lift(value):
        return value if isinstance(value, Q3) else Q3(F(value))

    def __add__(self, other):
        v = self.lift(other)
        return Q3(self.a + v.a, self.b + v.b)

    __radd__ = __add__

    def __neg__(self):
        return Q3(-self.a, -self.b)

    def __sub__(self, other):
        return self + -self.lift(other)

    def __rsub__(self, other):
        return self.lift(other) + -self

    def __mul__(self, other):
        v = self.lift(other)
        return Q3(self.a * v.a + 3 * self.b * v.b, self.a * v.b + self.b * v.a)

    __rmul__ = __mul__

    def sign(self):
        a, b = self.a, self.b
        if a == 0:
            return (b > 0) - (b < 0)
        if b == 0 or (a > 0) == (b > 0):
            return 1 if a > 0 else -1
        d = a*a - 3*b*b
        assert d != 0  # sqrt(3) is irrational
        return 1 if (a > 0) == (d > 0) else -1


Z, O, R3 = Q3(F(0)), Q3(F(1)), Q3(F(0), F(1))


def pt(a, b):
    return (Q3.lift(a), Q3.lift(b))


def plus(a, b):
    return tuple(x+y for x, y in zip(a, b))


def minus(a, b):
    return tuple(x-y for x, y in zip(a, b))


def scale(p, a):
    return tuple(a*x for x in p)


def dot(a, b):
    return sum(x*y for x, y in zip(a, b))


def cross(a, b):
    return a[0]*b[1] - a[1]*b[0]


def norm2(p):
    return dot(p, p)


def rot(c, s, p):
    x, y = p
    return (c*x - s*y, s*x + c*y)


def around(c, s, a, p):
    return plus(a, rot(c, s, minus(p, a)))


def orbit(fn, p, n):
    out = [p]
    for _ in range(n-1):
        out.append(fn(out[-1]))
    assert fn(out[-1]) == p and len(set(out)) == n
    return out


def edges(P):
    return zip(P, P[1:]+P[:1])


def avoids_edge(p, a, b, r):
    w = minus(p, a)
    d = minus(b, a)
    m, s = dot(w, d), norm2(d)
    if m.sign() <= 0:
        return (norm2(w)-r*r).sign() > 0
    if (m-s).sign() >= 0:
        return (norm2(minus(p,b))-r*r).sign() > 0
    c = cross(w, d)
    return (c*c-r*r*s).sign() > 0


p, q, w = pt(0,0), pt(F(-1,20),0), pt(F(-3,100),F(4,100))
cA = pt(F(-9,10),1)
g = lambda z: around(Z, O, cA, z)
gi = lambda z: around(Z, -O, cA, z)
q_orb,p_orb,w_orb = (orbit(g,z,4) for z in (q,p,w))
Av = [z for row in zip(q_orb,p_orb,w_orb) for z in row]
assert len(set(Av)) == 12
for a,b in edges(Av):
    assert cross(minus(a,cA),minus(b,cA)).sign() > 0
assert {z for z in Av if z[1]==Z} == {p,q}
assert all((z[0]+5).sign()>0 and (5-z[0]).sign()>0 and
           z[1].sign()>=0 and (10-z[1]).sign()>0 for z in Av)
v = pt(F(-3,5),F(4,5))
out = rot(Z,-O,v)
assert w == scale(v,F(1,20))
base_clearance = F(1,400)
assert all(avoids_edge(p,a,b,base_clearance) for a,b in edges(Av) if p not in (a,b))
for z in (p_orb[1:]):
    assert all(avoids_edge(z,a,b,base_clearance) for a,b in edges(Av) if z not in (a,b))
print("exact A star order and actual bottom segment: [(-1/20,0),(0,0)]")
ell = F(1,1000)
s = scale(v,ell)
cB = plus(scale(s,F(1,2)),scale(out,ell*R3*F(1,2)))
H60 = lambda z: around(O*F(1,2),R3*F(1,2),cB,z)
h = lambda z: around(-O*F(1,2),R3*F(1,2),cB,z)
hi = lambda z: around(-O*F(1,2),-R3*F(1,2),cB,z)
Bv = orbit(H60,p,6)
assert s in Bv and (Bv[1]==s or Bv[-1]==s)
assert {z for z in Bv if dot(z,out)==Z} == {p,s}
assert {z for z in Bv if z[1]==Z} == {p}
assert all(dot(z,out).sign()>=0 and z[1].sign()>=0 and
           (base_clearance**2-norm2(z)).sign()>0 for z in Bv)
other_ray = rot(-O*F(1,2),-R3*F(1,2),v)
assert other_ray == ((3+4*R3)*F(1,10),(3*R3-4)*F(1,10))
assert min(u.sign() for u in other_ray) == 1
h_orb = orbit(h,p,3)
assert s not in h_orb
print("exact B contact: strict side subsegment at p, with 120-degree upper fan")
eps = F(1,2**20)
centers = p_orb+h_orb[1:]
for i,z in enumerate(centers):
    assert (z[0]+5-eps).sign()>0 and (5-z[0]-eps).sign()>0
    assert (10-z[1]-eps).sign()>0
    if z!=p:
        assert (z[1]-eps).sign()>0
    for u in centers[:i]:
        assert (norm2(minus(z,u))-4*eps*eps).sign()>0
for z in p_orb[1:]:
    assert (norm2(z)-(2*ell+eps)**2).sign()>0
for z in h_orb[1:]:
    assert (dot(z,out)-eps).sign()>0 and ((base_clearance-eps)**2-norm2(z)).sign()>0
    assert all(avoids_edge(z,a,b,eps) for a,b in edges(Bv) if z not in (a,b))
assert all(avoids_edge(p,a,b,eps) for a,b in edges(Bv) if p not in (a,b))
print("six exact disjoint windows of radius 2^-20: one true rim, five interior")
comm = lambda z: g(h(gi(hi(z))))
t = comm(p)
assert norm2(t).sign()>0
for z in (pt(1,0),pt(0,1)):
    assert minus(comm(z),z)==t
u = lambda z: h(gi(z))  # angle 120 degrees minus 90 degrees
for z in (pt(1,0),pt(0,1)):
    assert minus(u(z),u(p)) == rot(R3*F(1,2),O*F(1,2),z)
print("nonzero commutator translation and exact 30-degree linear action")
print("all exact geometric regression assertions passed")
