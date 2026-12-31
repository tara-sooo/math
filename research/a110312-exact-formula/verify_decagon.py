"""Exact rational certificate for the estimates of ROUND-08.

Python 3.10+, standard library only. Decimal strings denote rationals.
Neither a numerical optimization nor any sampled directions are used.
Run without -O so all assertions are enabled.
"""

from fractions import Fraction as Q
from math import factorial


def atan_partial(q, last):
    return sum((-1)**i * q**(2*i+1) / (2*i+1) for i in range(last+1))


# Machin's identity, with alternating lower and upper truncations.
PI_LO = Q("3.141592653589793")
PI_HI = Q("3.141592653589794")
assert PI_LO < 16*atan_partial(Q(1, 5), 13) - 4*atan_partial(Q(1, 239), 4)
assert PI_HI > 16*atan_partial(Q(1, 5), 12) - 4*atan_partial(Q(1, 239), 5)


def trig(degrees, sine):
    a = PI_LO * abs(degrees) / 180
    b = PI_HI * abs(degrees) / 180
    assert 0 <= a <= b <= 1
    # On [0,1] use monotonicity of sine and cosine, then alternate.
    def partial(x, last):
        return sum((-1)**i * x**(2*i+sine) / factorial(2*i+sine)
                   for i in range(last+1))
    lo = partial(a if sine else b, 7)
    hi = partial(b if sine else a, 8)
    if sine and degrees < 0:
        lo, hi = -hi, -lo
    # Round outwards to reduce the size of subsequent fractions.
    den = 10**12
    return Q((lo*den)//1, den), Q(-((-hi*den)//1), den)


def sin(t):
    return trig(t, 1)


def cos(t):
    return trig(t, 0)


def triangle_fit():
    # 2*area of a cyclic triangle is bounded by the largest vertex triple.
    r2 = 1 / (5*sin(36)[0])
    assert r2 < Q(7, 12)**2
    assert r2*cos(18)[1]**2 < Q(".555")**2
    assert r2*(2*cos(18)[1] + sin(36)[1]) < Q(".85")
    assert Q(".587") < sin(36)[0]
    assert sin(18)[0] > Q(".263")

    def proj(t, x):
        return x*cos(t)[0] + (Q("1.58")-x)*sin(t)[0]
    def normal(t, x):
        return proj(t, x)/2
    def shifted(t, x):
        return proj(t+36, x)/2
    def three(t, x):
        return (proj(t+36, x) + cos(t-36)[0]) / (2+2*cos(36)[1])

    for a, b, theta in [(Q(".965"), Q(".98"), 19), (Q(".98"), Q(1), 17)]:
        for low, high, bound in [(0, 10, shifted), (10, theta, three),
                                 (theta, 36, normal)]:
            best = min(bound(t, x) for t in (low, high) for x in (a, b))
            assert best > Q(".5555")
            print(a, b, low, high, bound.__name__, "lower bound x 10^6:", best*10**6//1)


def chord_bounds():
    d, f, c = Q(".85"), Q(".526"), Q(".965")
    r = Q(7, 12)
    assert f*f+d*d < 1
    assert f > Q(1, 2)
    # Negative slope at an adjacent pair.
    assert (3 + 2*(f+d))/2 > 8*r*r
    # End of first segment against the second line, and vice versa.
    assert 2*f - 1 > 0
    assert f - (2*d-1-f) > d-f
    # Central span. c + sqrt(1-c^2) > 11/9.
    assert 1-c*c > (Q(11, 9)-c)**2
    assert 1-c*c < Q(".263")**2
    assert Q(".263")/(1+c) < Q(".135")
    assert 2*d-1 == Q(".7") and 2*Q(".7")**2 < 1
    assert d-f+(1-c)*d/f < Q(".385")
    assert Q(".58") + 1-c == Q(".615")
    assert Q(".58") + (Q(".135") - (c-d))*Q(".263") < Q(".586")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O")
    triangle_fit()
    chord_bounds()
    print("All rational inequalities verified.")
