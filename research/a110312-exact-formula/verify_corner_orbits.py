"""Exact arithmetic checks for ROUND-93, Python 3.10+, no -O.

The checks cover the rational parametrization, axial isometries and some
cyclotomic congruences. The Jordan curve argument is a paper proof.
"""
from fractions import Fraction as F
from itertools import product
from math import gcd, lcm


def check_rotation(t):
    # Half-angle coordinates. After multiplication by (1+t*t)**4 the
    # fourth-iterate identity has degree at most eight.
    d = 1+t*t
    c, s = (1-t*t)/d, 2*t/d
    assert c*c+s*s == 1
    x, y = 1, 0
    for _ in range(4):
        x, y = c*x+s*y, 1+c*y-s*x
    assert x-1 == 2*s*c*(1+2*c-4*s*c)
    # Rotation center (1/(2*t),1/2).
    a, b = 1/(2*t), F(1, 2)
    assert (c*a+s*b, 1+c*b-s*a) == (a, b)
    # q=2 requires 2*sin(theta)-1 = 0.
    assert d*(2*s-1) == 4*t-1-t*t
    # q=3 requires sin(3*theta/2) = cos(theta/2).
    assert 3*t*d-4*t**3-d == (1-t)*(t*t+2*t-1)
    if t >= F(1, 2):
        assert 4*t-1-t*t > 0 and (1-t)*(t*t+2*t-1) > 0
    # If the top right corner is hit first, T^2 is a translation.
    def flip(x, y):
        return 1-c*x-s*y, 1-s*x+c*y
    for p, q in ((0, 0), (1, 0), (0, 1)):
        assert flip(*flip(p, q)) == (p+1-c-s, q+1+c-s)
    assert c+s > 1


def check_axial():
    # Endpoints in both directions force the image square in the swapped
    # case. In the unswapped case vertical translation needs shift zero
    # to have a fixed point, vertical reflection needs offset one.
    X = {(0, 0), (1, 0)}
    Y = {(0, 1), (1, 1)}
    found = set()
    for swap, a, b in product((False, True), (-1, 1), (-1, 1)):
        def act(x, y):
            x, y = (y, x) if swap else (x, y)
            return (a*x+(1-a)//2, b*y+(1-b)//2)
        if not ({act(*P) for P in X} & X):
            assert {act(*P) for P in X} == Y
            found.add((swap, a, b))
    assert found == {(False, 1, -1), (False, -1, -1)}


def check_lift(n, M):
    assert M % (4*n) == 0
    # Start with 2*n-1, introduce the extra prime divisors one at a time.
    a, mod = 2*n-1, 4*n
    for p in (3, 5, 7, 11, 13):
        if M % p == 0 and mod % p:
            a += ((1-a)*pow(mod, -1, p) % p)*mod
            mod *= p
    assert a % 4 == 1 and a % n == n-1 and gcd(a, M) == 1


def main():
    if not __debug__:
        raise SystemExit("Enable assertions")
    ts = [F(j, 32) for j in range(1, 32)]
    assert len(set(ts)) > 8
    for t in ts:
        check_rotation(t)
    check_axial()
    count = 0
    for n in range(5, 10005, 2):
        for factor in (1, 72, 5*7*11*13):
            check_lift(n, lcm(4*n, factor))
            count += 1
    print("R93 rational rotation tests", len(ts), "axial cases 8, lifts", count)


if __name__ == "__main__":
    main()
