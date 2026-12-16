#!/usr/bin/env python3
"""Exact finite-step permutation selector over a Q(sqrt(2)) rotation."""
from dataclasses import dataclass
from fractions import Fraction as F
from functools import total_ordering

@total_ordering
@dataclass(frozen=True)
class Q2:
    a: F = F(0)
    b: F = F(0)

    def __post_init__(self):
        object.__setattr__(self, "a", F(self.a))
        object.__setattr__(self, "b", F(self.b))

    def __add__(self, other):
        return Q2(self.a + other.a, self.b + other.b)

    def __neg__(self):
        return Q2(-self.a, -self.b)

    def __sub__(self, other):
        return self + (-other)

    def scale(self, n):
        return Q2(n * self.a, n * self.b)

    def sign(self):
        a, b = self.a, self.b
        if b == 0:
            return (a > 0) - (a < 0)
        if a == 0:
            return (b > 0) - (b < 0)
        if a > 0 and b > 0:
            return 1
        if a < 0 and b < 0:
            return -1
        z = a*a - 2*b*b
        return ((z > 0) - (z < 0)) * (1 if a > 0 else -1)

    def __lt__(self, other):
        return (self - other).sign() < 0

    def floor(self):
        # Coarse rational bracket from 1 < sqrt(2) < 2. All corrections exact.
        u, v = sorted((self.a + self.b, self.a + 2*self.b))
        lo = u.numerator // u.denominator - 1
        hi = v.numerator // v.denominator + 2
        while hi - lo > 1:
            mid = (lo + hi) // 2
            if Q2(mid) <= self:
                lo = mid
            else:
                hi = mid
        return lo

    def mod1(self):
        return self - Q2(self.floor())


def pick(cuts, x):
    hits = [i for i in range(len(cuts)-1) if cuts[i] < x < cuts[i+1]]
    assert len(hits) == 1, (cuts, x)
    return hits[0]

def solve(alpha, cuts, perms, viability=None):
    zero, one = Q2(), Q2(1)
    assert alpha.b != 0  # Irrational over Q.
    assert list(cuts) == sorted(set(cuts)) and cuts[0] == zero and cuts[-1] == one
    k = len(perms[0])
    assert len(perms)+1 == len(cuts)
    assert all(sorted(p) == list(range(k)) for p in perms)
    if viability is None:
        viability = [set(range(k)) for _ in perms]
    assert len(viability) == len(perms)
    # Include the coordinate seam as a safe extra candidate, not an extra required jump.
    jumps = {zero, one}
    for a in cuts[:-1]:
        for b in cuts[:-1]:
            diff = b-a
            n = diff.b / alpha.b
            m = diff.a - n*alpha.a
            if n > 0 and n.denominator == 1 and m.denominator == 1:
                for j in range(1, int(n)+1):
                    jumps.add((a+alpha.scale(j)).mod1())
    jumps = sorted(jumps)
    checks = sorted(set(cuts) | set(jumps) | {(u-alpha).mod1() for u in jumps[:-1]})
    vals = [set(range(k)) for _ in jumps[:-1]]
    graph = [[] for _ in vals]
    for a,b in zip(checks,checks[1:]):
        x = (a+b).scale(F(1,2))
        p = pick(cuts,x)
        i,j = pick(jumps,x),pick(jumps,(x+alpha).mod1())
        vals[i] &= viability[p]
        perm = perms[p]
        inv = tuple(perm.index(q) for q in range(k))
        graph[i].append((j,perm))
        graph[j].append((i,inv))

    result = {}
    for root in range(len(vals)):
        if root in result:
            continue
        for q in sorted(vals[root]):
            trial = {root:q}
            todo = [root]
            okay = True
            while todo and okay:
                i = todo.pop()
                if trial[i] not in vals[i]:
                    okay = False
                    break
                for j,p in graph[i]:
                    v = p[trial[i]]
                    if j in trial:
                        okay = trial[j] == v
                        if not okay:
                            break
                    else:
                        trial[j] = v
                        todo.append(j)
            if okay:
                result.update(trial)
                break
        else:
            return None, len(jumps)-1
    return tuple(result[i] for i in range(len(vals))), len(jumps)-1

if __name__ == "__main__":
    u, v, h = Q2(), Q2(1), Q2(F(1,2))
    a = Q2(-1,1)
    identity, flip = (0,1), (1,0)
    onecut = (u,v)
    case = solve(a,onecut,[flip])
    assert case == (None,1)
    print("Permutation flip: pointwise feasible, finite-step selector", case)
    case = solve(a,(u,h,v),[identity,flip])
    assert case == (None,1)
    print("Unrelated real cuts:", case)
    cuts = sorted({u,h,v,(u-a).mod1(),(h-a).mod1()})
    perms = []
    for x,y in zip(cuts,cuts[1:]):
        r = (x+y).scale(F(1,2))
        p = (r+a).mod1()
        perms.append(identity if (r<h)==(p<h) else flip)
    case = solve(a,cuts,perms)
    assert case[0] is not None and set(case[0]) == {0,1}
    print("Connected jump endpoints support nonconstant selector:", case)
    case = solve(a,onecut,[(1,0,2)])
    assert case == ((2,),1)
    print("Single fixed viable state:", case)
