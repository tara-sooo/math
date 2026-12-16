#!/usr/bin/env python3
"""Exact decision for finite relational walks over a fixed irrational Q(sqrt(2)) rotation."""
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

def advance(states, relation):
    return frozenset(v for u, v in relation if u in states)

def decide(alpha, boundaries, symbol_relations, states):
    """Return yes/stabilization or no/forbidden word; generic phases only."""
    assert alpha.b != 0
    zero, one = Q2(0), Q2(1)
    assert tuple(boundaries) == tuple(sorted(set(boundaries)))
    assert boundaries[0] == zero and boundaries[-1] == one
    assert len(boundaries) == len(symbol_relations) + 1
    all_states = frozenset(states)

    def word_at(r, start, stop):
        values = []
        for j in range(start, stop):
            y = (r + alpha.scale(j)).mod1()
            candidates = [k for k in range(len(symbol_relations))
                          if boundaries[k] < y < boundaries[k+1]]
            assert len(candidates) == 1, (r, j, y)
            values.append(candidates[0])
        return tuple(values)

    def forward(word):
        states_now = all_states
        for i in word:
            states_now = advance(states_now, symbol_relations[i])
        return states_now

    N = 1
    while True:
        cuts = sorted({zero, one} | {
            (beta - alpha.scale(j)).mod1()
            for beta in boundaries[:-1] for j in range(-N, 1)
        })
        stable = True
        for lo, hi in zip(cuts, cuts[1:]):
            r = (lo + hi).scale(F(1, 2))
            word = word_at(r, -N, 1)
            # P_N(r) followed by the step at r gives P_{N+1}(Rr).
            extended = forward(word)
            if not extended:
                return ("no", N, word)
            after = forward(word[1:])
            if extended != after:
                stable = False
        if stable:
            return ("yes", N, len(cuts) - 1)
        N += 1

if __name__ == "__main__":
    alpha = Q2(-1, 1)
    cuts = (Q2(0), Q2(F(3, 5)), Q2(1))
    syn = ({(0, 0), (1, 0)}, {(0, 1), (1, 1)})
    assert decide(alpha, cuts, syn, {0, 1})[0] == "yes"
    flip = ({(0, 1), (1, 0)},) * 2
    assert decide(alpha, cuts, flip, {0, 1})[0] == "yes"
    repeat = ({(1, 0)}, {(0, 1), (1, 1)})
    ans = decide(alpha, cuts, repeat, {0, 1})
    assert ans[0] == "no" and any(a == b == 0 for a,b in zip(ans[2], ans[2][1:]))
    delayed = ({(0, 0), (1, 0), (2, 1)}, {(0, 0), (1, 1), (2, 2)})
    d = decide(alpha, cuts, delayed, {0, 1, 2})
    assert d[0] == "yes" and d[1] > 1
    longer = ({(0, 1), (1, 2)}, {(0, 0), (1, 0), (2, 0)})
    w = decide(alpha, (Q2(0), Q2(F(9, 10)), Q2(1)), longer, {0, 1, 2})
    assert w[0] == "no" and (0, 0, 0) == w[2]
    print("Delayed synchronization:", d)
    print("Longer forbidden block:", w)
    print("Synchronizing feasible:", decide(alpha, cuts, syn, {0, 1}))
    print("Permutation feasible pointwise:", decide(alpha, cuts, flip, {0, 1}))
    print("Forbidden repeated symbol:", ans)
