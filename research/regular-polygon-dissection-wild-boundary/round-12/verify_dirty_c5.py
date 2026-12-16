#!/usr/bin/env python3
"""Exact C5 local-port regression.  Standard library only; no geometry sampling."""
from dataclasses import dataclass
from fractions import Fraction as Q
from itertools import product

# Rationals in Q[z]/(1+z+z^2+z^3+z^4), canonical degree < 4.
ZERO = (0, 0, 0, 0)
ONE = (1, 0, 0, 0)
Z = (0, 1, 0, 0)

def add(a, b):
    return tuple(x+y for x, y in zip(a, b))

def neg(a):
    return tuple(-x for x in a)

def sub(a, b):
    return add(a, neg(b))

def scale(a, c):
    return tuple(x*c for x in a)

def mul(a, b):
    e = [0]*7
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            e[i+j] += x*y
    for k in range(6, 3, -1):
        for j in range(4):
            e[k-4+j] -= e[k]
    return tuple(e[:4])

ZPOW = [ONE]
for _ in range(4):
    ZPOW.append(mul(ZPOW[-1], Z))

def zp(k):
    return ZPOW[k % 5]

assert mul(ZPOW[-1], Z) == ONE
assert len(set(ZPOW)) == 5
assert all(zp(k) != ONE for k in range(1, 5))

@dataclass(frozen=True)
class Affine:
    k: int
    b: tuple

    def __call__(self, x):
        return add(mul(zp(self.k), x), self.b)

    def compose(self, other):
        """self after other"""
        return Affine((self.k+other.k) % 5, self(other.b))

    def inverse(self):
        return Affine(-self.k % 5, neg(mul(zp(-self.k), self.b)))

def power(g, n):
    r = ID
    for _ in range(n):
        r = g.compose(r)
    return r

ID, G, H = Affine(0, ZERO), Affine(1, ZERO), Affine(1, ONE)
LABEL = {"id": ID, "g": G, "h": H}
P = H.compose(G)
assert power(P, 5) == ID and all(power(P, i) != ID for i in range(1, 5))
assert H.compose(G.inverse()) == Affine(0, ONE)
# 1/(1-z^2) = (4 + 3 z^2 + 2 z^4 + z^6)/5.
O = scale(add(add(scale(ONE, 4), scale(zp(2), 3)),
              add(scale(zp(4), 2), zp(6))), Q(1, 5))
assert mul(sub(ONE, zp(2)), O) == ONE and P(O) == O

frames = [ID]
for i, name in enumerate(("g", "h")*5):
    assert frames[-1] == (power(P, i//2) if i % 2 == 0
                          else G.compose(power(P, i//2)))
    frames.append(LABEL[name].compose(frames[-1]))
assert frames[0] == frames[-1] and len(set(frames[:-1])) == 10

# Order: S_Fi -> T_F(i+1) by g/h, then T_F(i+1) -> S_F(i+1) by id.
ports = []
edges = []
for i, name in enumerate(("g", "h")*5):
    ports += [("S", frames[i]), ("T", frames[i+1])]
    edges += [name, "id"]
assert len(ports) == len(set(ports)) == 20
shadow = {"S": [], "T": []}
main = {tag: {f for t, f in ports if t == tag} for tag in ("S", "T")}
for i, (tag, f) in enumerate(ports):
    nxt, fn = ports[(i+1) % len(ports)]
    assert tag != nxt
    assert ((LABEL[edges[i]].compose(f) if tag == "S"
             else LABEL[edges[i]].inverse().compose(f)) == fn)
    incident = {edges[i-1], edges[i]}
    assert len(incident) == 2
    unused, = LABEL.keys() - incident
    s = LABEL[unused].compose(f) if tag == "S" else LABEL[unused].inverse().compose(f)
    shadow[nxt].append(s)

pows = [power(P, j) for j in range(5)]
def after(g, fam):
    return {g.compose(f) for f in fam}
assert main["S"] == main["T"] == set(pows) | after(G, pows)
assert set(shadow["S"]) == after(G.inverse(), pows) | after(H.inverse().compose(G), pows)
assert set(shadow["T"]) == after(H, pows) | after(power(G, 2), pows)
assert {f(O) for f in main["S"]} == {O, mul(Z, O)}
assert {f(O) for f in shadow["S"]} == {mul(zp(-1), O), mul(add(sub(ONE, zp(-1)), Z), O)}
assert {f(O) for f in shadow["T"]} == {mul(zp(2), O), mul(sub(add(ONE, Z), zp(2)), O)}
for tag in ("S", "T"):
    assert len(shadow[tag]) == len(set(shadow[tag])) == len(main[tag]) == 10
    assert not (set(shadow[tag]) & main[tag])
    assert len({f(O) for f in shadow[tag]}) == 2
    assert not ({f(O) for f in shadow[tag]} & {O, mul(Z, O)})
    print(f"{tag}: 10 distinct main and 10 distinct shadow frames, no collisions")
print("C5 exact affine return: (h g)^5 = id; all 20 edges and unused-label shadow identities verified")

def matchings(vac):
    """Exhaustive: a single initial bit e[-1] determines the full solution."""
    solutions = []
    for initial in (0, 1):
        prev = initial
        trace = []
        for v in vac:
            prev = 1-v-prev
            if prev not in (0, 1):
                break
            trace.append(prev)
        else:
            if prev == initial:
                solutions.append(tuple(trace))
    return solutions

dimers = ((0, 1), (2, 3))
baseline = tuple(int(i % 2 == 0) for i in range(20))
for bits in product((0, 1), repeat=2):
    vac = [0]*20
    for bit, dimer in zip(bits, dimers):
        for i in dimer:
            vac[i] = bit
    result = matchings(vac)
    if any(bits):
        expected = [tuple(x*(1-v) for x, v in zip(baseline, vac))]
    else:
        expected = [baseline, tuple(1-x for x in baseline)]
    assert result == expected
    print(f"vacancy dimers {bits}: {len(result)} matching(s): "
          + " ".join("".join(map(str, r)) for r in result))
print("All four selected vacancy combinations verified by exhaustive seed propagation.")
print("Scope: exact frame identities/distinctness and binary occupancy only; no geometric sine-comb or global dissection verification.")

