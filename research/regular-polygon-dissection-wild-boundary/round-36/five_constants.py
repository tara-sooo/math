"""Outward rational intervals for the constants in check_five.cpp."""
from fractions import Fraction as F
from math import isqrt

K = 10**36

class I:
    def __init__(self, a, b=None):
        self.a = F(a)
        self.b = F(a if b is None else b)
        assert self.a <= self.b

    def __add__(self, x):
        x = interval(x)
        return I(self.a + x.a, self.b + x.b)

    __radd__ = __add__

    def __neg__(self):
        return I(-self.b, -self.a)

    def __sub__(self, x):
        return self + -x

    def __rsub__(self, x):
        return x + -self

    def __mul__(self, x):
        x = interval(x)
        values = [a*b for a in (self.a, self.b) for b in (x.a, x.b)]
        return I(min(values), max(values))

    __rmul__ = __mul__

    def __truediv__(self, x):
        x = interval(x)
        assert x.a > 0
        return self * I(1/x.b, 1/x.a)

    def sqrt(self):
        assert self.a >= 0
        return I(F(isqrt(int(self.a*K*K)), K), F(isqrt(int(self.b*K*K))+1, K))


def interval(x):
    return x if isinstance(x, I) else I(x)


def check(value, lo, hi):
    scaled = value * 10**7
    assert lo < scaled.a <= scaled.b < hi


root = I(3).sqrt()
c = (I(5).sqrt() + 1)/4
s = (1 - c*c).sqrt()
u, v = 2*c*c - 1, 2*s*c
length = (10*v/root).sqrt()
for value, rounded in [(root/2, 8660254), (c, 8090170), (s, 5877853),
                       (u, 3090170), (v, 9510565), (length/root, 13528892)]:
    check(value, rounded-1, rounded+1)
check(length, 23432727, 23432728)
check(2*v, 19021130, 19021131)
check(2*s, 11755704, 11755706)
# Angles 120 - 36, 120 - 72 in degrees.
for x, y, top in [(c, s, 15595458), (u, v, 7711589)]:
    cos_t = (-x + root*y)/2
    sin_t = (root*x + y)/2
    check(root*sin_t/(1 + cos_t), top-4, top)
assert (length/root*3/2).a > (2*v).b
print("pentagon constants OK")
