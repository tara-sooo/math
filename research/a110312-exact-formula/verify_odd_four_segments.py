"""Independent check of the four-segment obstruction in ROUND-77.

No floating point or LP library. Coordinates are centers times 12.
Each inequality is (coefficients, constant, strict), with
sum(coeff_i*x_i) + constant >= 0 (or > 0 for strict).
Coefficients are integer pairs representing a + b*sqrt(3).
"""
from itertools import product
from math import gcd


def sign(z):
    a, b = z
    if not b or not a or a*b > 0:
        return (a+b > 0) - (a+b < 0)
    return (1 if a > 0 else -1) * (1 if a*a > 3*b*b else -1)


def mul(z, w):
    a, b = z
    c, d = w
    return a*c + 3*b*d, a*d + b*c


def neg(z):
    return -z[0], -z[1]


def add(z, w):
    return z[0]+w[0], z[1]+w[1]


ZERO = (0, 0)
ONE = (1, 0)
ROOT = (0, 1)


def constraints():
    # Order of sides is bottom, right, top, left. A segment of direction
    # v=(sqrt(3), +/-1) or (1, +/-sqrt(3)) has scaled endpoints 12*C +/- 3*v.
    along = ((0, 3), (12, -3))
    near = ((3, 0), (7, 0))
    far = ((5, 0), (9, 0))
    bounds = [along, near, far, along, along, far, near, along]
    for i, (lo, hi) in enumerate(bounds):
        row = [ZERO]*8
        row[i] = ONE
        yield tuple(row), neg(lo), True
        row[i] = neg(ONE)
        yield tuple(row), hi, True


def choices(i, j, lines):
    # Two nonparallel segments have disjoint relative interiors only
    # if one lies weakly to one side of the other's supporting line.
    for p, q in ((i, j), (j, i)):
        x, y = lines[p]
        a, b = lines[q]
        det = add(mul(x, b), neg(mul(y, a)))
        assert sign(det)
        rhs = mul((-3*sign(det), 0), det)
        for u, v in ((neg(y), x), (y, neg(x))):
            row = [ZERO]*8
            row[2*q:2*q+2] = u, v
            row[2*p:2*p+2] = neg(u), neg(v)
            yield tuple(row), rhs, False


def feasible(rows):
    """Fourier-Motzkin elimination, keeping track of open bounds."""
    clean = set()
    for r, d, s in rows:
        if all(x == ZERO for x in r):
            if sign(d) < int(s):
                return False
        else:
            clean.add((r, d, s))
    rows = clean
    while rows:
        width = len(next(iter(rows))[0])
        counts = []
        for i in range(width):
            a = sum(sign(row[i]) == 1 for row, _, _ in rows)
            b = sum(sign(row[i]) == -1 for row, _, _ in rows)
            counts.append((a*b-a-b, i))
        _, i = min(counts)
        groups = {-1: [], 0: [], 1: []}
        for row, d, strict in rows:
            c = row[i]
            groups[sign(c)].append((row[:i]+row[i+1:], d, strict, c))
        rows = {(r, d, s) for r, d, s, _ in groups[0]}
        for r, a, s, c in groups[1]:
            for t, b, u, e in groups[-1]:
                def combine(x, y):
                    return add(mul(neg(e), x), mul(c, y))

                rr = tuple(map(combine, r, t))
                dd = combine(a, b)
                if all(x == ZERO for x in rr):
                    if sign(dd) < int(s or u):
                        return False
                    continue
                g = gcd(*(x for pair in rr+(dd,) for x in pair))
                if g > 1:
                    rr = tuple((x//g, y//g) for x, y in rr)
                    dd = dd[0]//g, dd[1]//g
                rows.add((rr, dd, s or u))
    return True


def main():
    # Include both signs on each side. Only adjacent pairs are tested.
    base = tuple(constraints())
    # Positive controls and the distinction between equality and strict bounds.
    assert feasible(base)
    assert feasible(base+(((ZERO,)*8, ZERO, False),))
    assert not feasible(base+(((ZERO,)*8, ZERO, True),))
    example = [(ROOT, ONE), (ONE, ROOT)]*2
    for i in range(4):
        assert any(feasible(base+(c,)) for c in choices(i, (i+1) % 4, example))
    total = 0
    for slopes in product((-1, 1), repeat=4):
        lines = [(ONE, (0, s)) if i % 2 else (ROOT, (s, 0))
                 for i, s in enumerate(slopes)]
        tests = [tuple(choices(i, (i+1) % 4, lines)) for i in range(4)]
        for pick in product(*tests):
            assert not feasible(base+pick), (slopes, pick)
            total += 1
    assert total == 4096
    print("Infeasible systems:", total)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O")
    main()
