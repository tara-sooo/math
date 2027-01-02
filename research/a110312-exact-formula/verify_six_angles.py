"""Finite and symbolic checks for ROUND-99 and ROUND-100 (Python 3.10+).

Run with assertions enabled and SymPy installed. Nothing here enumerates
the possible shapes of pieces or certifies the existence of a dissection.
"""
from collections import Counter
from itertools import product
from math import gcd

from sympy import Matrix, expand, symbols


def endpoints():
    # Direction classes alpha=0, beta=1 in units of beta-alpha.
    # The rotation part has zero offset. A reflection has unknown offset h.
    # Compute the two images in positive boundary order in the target.
    states = {}
    for det, tau in product((1, -1), repeat=2):
        a, b = 0, det
        if det*tau < 0:
            a, b = b, a
        assert a-b == -tau
        states[det, tau] = (a, b)
    # Three signs with a common nonzero defect cannot sum to zero.
    assert all(sum(signs) for signs in product((1, -1), repeat=3))
    cases = Counter()
    for motions in product(states, repeat=3):
        differences = {states[m][0]-states[m][1] for m in motions}
        if len(differences) != 1:
            continue
        assert len({tau for det, tau in motions}) == 1
        tau = motions[0][1]
        positive = sum(det == 1 for det, _ in motions)
        cases[tau, positive] += 1
        if tau == -1 and 0 < positive < 3:
            rot = states[1, -1]
            ref = states[-1, -1]
            assert rot == (1, 0) and tuple(v+1 for v in ref) == rot
    assert sum(cases.values()) == 16
    return sum(cases.values())


def split_rank():
    # Two triples a+b=c with two external lengths 1,D and two
    # pairs of equal lengths. Check that any singular placement
    # would force 1 or D to vanish or 1=D or 1=-D.
    table = Counter()
    for i, j in product(range(6), repeat=2):
        if i == j:
            continue
        free = sorted(set(range(6))-{i, j})
        for partner in free[1:]:
            cols = [0 if k in (free[0], partner) else 1 for k in range(6)]
            cols[i], cols[j] = 2, 3
            A = Matrix.zeros(2, 4)
            for k, col in enumerate(cols):
                A[k//3, col] += -1 if k % 3 == 2 else 1
            rank = A[:, :2].rank()
            table[rank] += 1
            if rank < 2:
                # Reject the system whenever external lengths are
                # positive and distinct.
                constraints = [list(v.T*A[:, 2:])
                               for v in A[:, :2].T.nullspace()]
                assert any((x == 0) != (y == 0) or abs(x) == abs(y) != 0
                           for x, y in constraints)
    assert sum(table.values()) == 90
    return dict(table)


def arc_orbits():
    # Modulo 2, every unit side contributes one bit at its direction.
    # The chord lengths have a separate bit set. Use the central edge
    # as index zero in the first cap and cyclically shift the other cap.
    ds = set()
    checked = 0
    for m in range(1, 251):
        n, s = 8*m+5, 2*m+1
        for g in range(1, n+1, 2):
            if n % g:
                continue
            d = n//g
            assert gcd(n, 2*g) == g
            mask = 0
            for i in range(-m, m+1):
                mask ^= 1 << (i % d)
            a = mask.bit_count()
            j = (d-1)//4 if d % 4 == 1 else (3*d-1)//4
            assert s % d == j
            assert a == (j if (s//d) % 2 == 0 else d-j)
            assert 4*min(a, d-a) <= d+1
            universe = (1 << d)-1
            shifted = mask
            for offset in range(d):
                difference = (mask ^ shifted).bit_count()
                b = d-difference+2*(offset != 0)
                assert b % 2 == 1
                if not offset:
                    assert b == d
                else:
                    assert b >= d-2*min(a, d-a)+2
                    assert 2*b >= d+3
                if b <= 7:
                    assert d in (1, 3, 5, 7, 9, 11)
                    if d >= 9:
                        assert b == 7
                    if gcd(n, 1155) == 1:
                        assert d == 1
                    ds.add(d)
                shifted = ((shifted << 1) & universe) | (shifted >> (d-1))
                checked += 1
            assert shifted == mask
    assert ds == {1, 3, 5, 7, 9, 11}
    return sorted(ds), checked


def chord_quadratic():
    # X,Y,U,V below denote the IMAGES under f. The original two
    # vectors (X,Y) and (U,V) are parallel before f, not necessarily after.
    X, Y, U, V, c, s = symbols("X Y U V c s")
    rot = Matrix([[c, -s], [s, c]])

    def area2(sign):
        return Matrix.hstack(Matrix([X, sign*Y]),
                             rot*Matrix([U, sign*V])).det()

    form = X*V-Y*U
    assert expand(area2(1)-area2(-1)-2*c*form) == 0
    assert expand(4*form-((X+V)**2+(Y-U)**2-(X-V)**2-(Y+U)**2)) == 0
    assert Matrix([X+V, Y-U, X-V, Y+U]).jacobian([X, Y, U, V]).det() != 0

    # A normalized triangle of rational angles, with third vertex
    # (a,b), scaled by a complex edge z=(x,y), as in R99 (2).
    x, y, a, b = symbols("x y a b")
    for sign in (1, -1):
        z = Matrix([[x, -sign*y], [sign*y, x]])
        assert expand((z*Matrix([[1, a], [0, b]])).det()-b*(x*x+y*y)) == 0


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Enable assertions")
    print("R99 endpoint sign patterns", endpoints())
    print("R100 two-split systems by rank", split_rank())
    print("R100 indices not excluded by b<=7, shifts checked", arc_orbits())
    chord_quadratic()
    print("R99/100 symbolic chord formulas and signature OK")
