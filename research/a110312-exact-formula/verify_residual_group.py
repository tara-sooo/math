"""Finite checks for ROUND-94 and ROUND-95. Python 3.10+, no -O.

Formal vectors are indexed by the exponent of a primitive n-th root.
A convex angular order is not needed for the signed-area identities.
"""
from collections import Counter
from fractions import Fraction as Q
from math import gcd


def main_word(p, q, r):
    # A single parent of p+q+r edges, with each block reversed.
    A = list(reversed(range(p)))
    B = list(reversed(range(p, p+q)))
    C = list(reversed(range(p+q, p+q+r)))
    # (direction index, sign), with the upper path traversed backwards.
    return [(a, 1) for a in A+B+C]+[(a, -1) for a in (C+B+A)[::-1]]


def formal_area(word, n):
    # Coefficients of sin(2*pi*j/n) in twice the signed area, no floats.
    res = [0]*n
    for i, (a, s) in enumerate(word):
        for b, t in word[i+1:]:
            j = (b-a) % n
            if j != 0:
                res[min(j, n-j)] += s*t*(1 if 2*j < n else -1)
    return tuple(res)


def lens(start, size):
    return ([(j, 1) for j in range(start, start+size)] +
            [(j, -1) for j in range(start, start+size)])


def check_cut(n, p, q, r):
    word = main_word(p, q, r)
    assert Counter(a for a, s in word if s == 1) == Counter(
        a for a, s in word if s == -1)
    t = formal_area(word, n)
    reverse = formal_area([(-a, s) for a, s in word], n)
    assert all(x == -y for x, y in zip(t, reverse))
    assert formal_area([(-a, -s) for a, s in word[::-1]], n) == t
    small = [formal_area(lens(i, size), n)
             for i, size in ((0, p), (p, q), (p+q, r))]
    parent = formal_area(lens(0, p+q+r), n)
    assert tuple(sum(row) for row in zip(t, *small)) == parent


def check_orbits(n, order, reflection):
    # Embed the unoriented directions R/(pi Z) in Z/(n*order)Z.
    # Rotate by 2*pi/order. A reflection that preserves the original
    # directions acts by a-j there. The identity is one such shift.
    modulus = n*order
    step = gcd(modulus, 2*n)
    counts = Counter()
    for j in range(n):
        key = j*order % step
        if reflection is not None:
            key = min(key, ((reflection-j)*order) % step)
        counts[key] += 1
    odd = sum(c % 2 for c in counts.values())
    assert odd == (n//gcd(n, order) if reflection is None else 1)


def check_counts():
    # Check the extremal right-hand side from the angle graph, the
    # dimension bound and the minus one for the arithmetic dependence.
    upper = set()
    for r in range(1, 10, 2):
        for b in range(1, r+1, 2):
            for p in range(3):
                budget = p+(r-b)//2-1
                upper.add(budget)
    assert max(upper) == 5 and min(upper) == -1
    for prime in (13, 29, 37, 53, 61):
        for order in range(2, 10*prime, 2):
            if prime//gcd(prime, order) <= 9:
                assert order % (2*prime) == 0


def check_quadratic():
    # Squared norm of x=a+w*b and the coefficient comparison in R95.
    # Work symbolically with w^2 = 2 in the example.
    a, b = (Q(3), Q(4)), (Q(4), Q(-3))
    norm = lambda t: sum(x*x for x in t)
    assert sum(x*y for x, y in zip(a, b)) == 0
    assert norm(a)+2*norm(b) == 75
    for t in range(-10, 11):
        u, v = Q(t, 7), Q(t*t+1, 5)
        x = tuple(u*j+v*k for j, k in zip(a, b))
        assert norm(x) == 25*u*u+25*v*v


def main():
    if not __debug__:
        raise SystemExit("Enable assertions")
    cuts = groups = 0
    for m in range(1, 13):
        n = 8*m+5
        for size in range(3, 2*m+2, 2):
            for p in range(1, size-1, 2):
                for q in range(1, size-p, 2):
                    check_cut(n, p, q, size-p-q)
                    cuts += 1
    for m in range(1, 41):
        n = 8*m+5
        for order in range(1, 81):
            for ref in (None, 0, 1, n//2):
                check_orbits(n, order, ref)
                groups += 1
    check_counts()
    check_quadratic()
    print("R94/95 signed areas and paired edges", cuts, "direction groups", groups)


if __name__ == "__main__":
    main()
