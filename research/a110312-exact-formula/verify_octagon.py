"""Rational bounds for the octagon geometry in ROUND-11. Python 3.10+."""

from fractions import Fraction as Q
from verify_decagon import cos, sin


def root_bracket():
    lo, hi = Q("1.414213"), Q("1.414214")
    assert lo**2 < 2 < hi**2
    return lo, hi


def supports():
    _, hi = root_bracket()
    assert (1+hi)/8 < Q(".55")**2

    def p(angle):
        if angle > 45:
            return Q(".9")*sin(90-angle)[0] + Q(".7")*cos(90-angle)[0]
        return Q(".9")*cos(angle)[0] + Q(".7")*sin(angle)[0]

    def first(t):
        return p(t+45)/2

    def second(t):
        return (p(t+45) + cos(t-45)[0])/(2+hi)

    def third(t):
        return p(t)/2

    for f, a, b in [(first, 0, 6), (second, 6, 24), (third, 24, 45)]:
        bound = min(f(a), f(b))
        assert bound > Q(".55")
        print(f.__name__, "minimum lower bound x 10^6:", bound*10**6//1)


def chords():
    r, R = root_bracket()
    d, f = Q(".8536"), Q(".5208")
    # 2*area for the largest vertex triple, and the two coordinates
    # of a corner chord.
    assert (2+R)/4 < d
    assert d*d + f*f < 1
    assert f > Q(".5") and (3+2*(d+f))/2 > 2*R
    assert f-(2*d-1-f) > d-f

    # The vertical span s is at most 2*d-1.
    total = 2*R-Q("1.5")
    assert 1-Q(".90")**2 > (total-Q(".90"))**2
    # Thus c > .70, ruling out c <= s.
    assert Q(".70")**2 < 1-(2*d-1)**2
    assert 2*Q(".70") > total

    # Clearance for a putative diagonal.
    assert r/2 > Q(".70")
    assert d-r/2+Q(".10") < Q(".30")
    assert d < Q(".90")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O")
    supports()
    chords()
    print("All octagon inequalities verified.")
