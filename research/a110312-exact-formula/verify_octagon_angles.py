"""Exact bounds for ROUND-12. All decimal constants denote rationals."""

from fractions import Fraction as Q
from verify_decagon import cos, sin


def support_bounds():
    assert Q("1.414214")**2 > 2
    assert (1+Q("1.414214"))/8 < Q(".55")**2

    def p(t, x):
        y = Q("1.41") - Q(".8")*x
        if t > 45:
            return x*sin(90-t)[0] + y*cos(90-t)[0]
        return x*cos(t)[0] + y*sin(t)[0]

    def b1(t, x):
        return p(t+45, x)/2

    def b2(t, x):
        return (p(t+45, x) + cos(t-45)[0])/Q("3.414214")

    def b3(t, x):
        return p(t, x)/2

    for left, right, cut in [(Q(".90"), Q(".95"), 24), (Q(".95"), Q(1), 19)]:
        for f, a, b in [(b1, 0, 6), (b2, 6, cut), (b3, cut, 45)]:
            z = min(f(t, x) for t in (a, b) for x in (left, right))
            assert z > Q(".55")
            print(left, right, f.__name__, "minimum x 10^6, rounded down:", z*10**6//1)


def angles():
    d, f = Q(".8536"), Q(".5208")
    assert sin(31)[1] < f
    assert sin(38)[0] > Q(".61")
    # s - 8 s^2 / 19 is increasing up to 1.
    assert 2*Q(8, 19) < 1
    assert Q(".25")-Q(8, 19)*Q(".25")**2 > Q(".22")
    c = Q(".968")
    assert c*c + Q(".25")**2 < 1
    assert Q(".8")*Q(".25")/(1+c) < c-d
    assert d-Q(".61")+(1-c)*d/f < Q(".30")
    assert c > d and 1-c < f
    # Four circular gaps can only be traversed one at a time.
    lo, hi = 45-38, 45-31
    assert 3*hi < 45 and 45-2*hi > hi
    assert hi-lo <= lo


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O")
    support_bounds()
    angles()
    print("Verified all six support rectangles and the angular bounds.")
