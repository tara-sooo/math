"""Exact checks for ROUND-96 to ROUND-98. Python 3.10+ with SymPy.

No floating point tolerance is used in the identities. The drawing in
ROUND-98 is illustrative and is not an input to the calculations.
"""
from math import gcd, lcm
from fractions import Fraction as Q

from sympy import Rational, cancel, factor, sqrt, symbols


def exact_zero(expr):
    # Equality as rational functions.
    assert cancel(expr) == 0


def signs():
    count = 0
    for n in range(3, 10001):
        if n in (4, 12):
            continue
        M = lcm(4, n)
        if n % 4:
            a = next(t for t in range(1, M, n) if t % 4 == 3)
        else:
            j = n//4
            a = 2*j-1 if j % 2 == 0 else j-(2 if j % 4 == 1 else 4)
        assert 0 < 2*(a % n) < n and a % 4 == 3 and gcd(a, M) == 1
        count += 1
    return count


def test_transfer():
    # Work over the rational function field in L, r and z. Prime is
    # substitution at -L, not complex conjugation.
    L, r, z = symbols("L r z")
    c = L**2
    u, g = Rational(3, 5), Rational(4, 5)
    v = 2*g*r/(1-c*r*r)
    w = g*(1+c*r*r)/(1-c*r*r)
    x = u+v*L

    def prime(a):
        return a.subs(L, -L)

    def norm(a):
        return a*prime(a)

    exact_zero(w*w-c*v*v-g*g)
    exact_zero(1-norm(x)-w*w)
    p, q = (1-x*x)/(1+x*x), 2*x/(1+x*x)
    D = norm(1+x*x)
    exact_zero(p*p+q*q-1)
    exact_zero((p-prime(p))*D+8*u*v*L)
    exact_zero((q-prime(q))*D-4*v*L*w*w)
    t0 = D/(sqrt(8*u)*v*w)
    t = t0*(z-L)/(z+L)
    exact_zero(norm(t)-t0*t0)
    exact_zero(norm(t)*(p-prime(p))*(q-prime(q))/2+2*c)
    # Also check the three formal tensor coefficients independently.
    def split(a):
        return factor((a+prime(a))/2), factor((a-prime(a))/(2*L))

    def tensor(a, b):
        x0, x1 = split(a)
        y0, y1 = split(b)
        return x0*y0, x0*y1+x1*y0, x1*y1

    source = tensor(t*p, t*q)
    target = tensor(t, t*p*q)
    for a, b, goal in zip(source, target, (-c, 0, 1)):
        exact_zero(b-a-goal)


def area2(poly):
    return sum(a*d-b*c for (a, b), (c, d) in zip(poly, poly[1:]+poly[:1]))


def triangle_key(tri):
    return tuple(sorted((a-c)**2+(b-d)**2
                        for (a, b), (c, d) in zip(tri, tri[1:]+tri[:1])))


def test_triangles(p, q):
    # Normalize t=1. U has width q and height p.
    assert p*p+q*q == 1 and 0 < p < 1 and q > 0
    O, A, B, C = (0, 0), (q, 0), (q, p), (0, p)
    T = q**3, p*q*q  # projection of A on the diagonal OB
    src = [[O, B, C], [O, A, T], [T, A, B]]
    h = p*q
    P, R, S = (1, 0), (1, h), (0, h)
    D = q*q, h
    dst = [[O, P, D], [O, D, S], [D, P, R]]
    for tris in (src, dst):
        assert all(area2(tri) > 0 for tri in tris)
        assert sum(area2(tri) for tri in tris) == 2*h
    assert list(map(triangle_key, src)) == list(map(triangle_key, dst))


def fourier():
    # Exact DFT check for b=1 and b=1+cos(2*pi/m). Expand g^k as a
    # polynomial in the generator, use integer Ramanujan sums for the
    # primitive roots, and compare in the cyclotomic quotient.
    from sympy import Poly, cyclotomic_poly, mobius, totient
    X = symbols("X")
    counts = []
    for m in (12, 16, 20, 24, 28, 32, 40, 48):
        phi = Poly(cyclotomic_poly(m, X), X, domain="QQ")
        sums = []
        for j in range(m):
            d = m//gcd(m, j)
            sums.append(int(mobius(d)*totient(m)//totient(d)))
        coeff = [1]+[0]*(m-1)
        last = False
        for k in range(1, 500):
            # 2^k times g^k, reduced modulo X^m-1.
            coeff = [2*x+coeff[j-1]+coeff[(j+1) % m]
                     for j, x in enumerate(coeff)]
            trace = [sum(c*sums[(a-j) % m] for a, c in enumerate(coeff))
                     for j in range(m)]
            good = all(t*(m-4*min(j, m-j)) > 0 or 4*min(j, m-j) == m
                       for j, t in enumerate(trace))
            if good:
                error = Poly(sum((t-m*c)*X**j
                                 for j, (t, c) in enumerate(zip(trace, coeff))),
                             X, domain="QQ")
                assert error.rem(phi).is_zero
                if last:
                    counts.append((m, k-1))
                    break
            last = good
        else:
            raise AssertionError(m)
    return counts


def main():
    if not __debug__:
        raise SystemExit("Enable assertions")
    print("R96 admissible exponents", signs())
    print("R97 (modulus, common exponent)", fourier())
    test_transfer()
    for j in range(1, 101):
        x = Q(j, j+1)
        test_triangles((1-x*x)/(1+x*x), 2*x/(1+x*x))
    print("R98 symbolic identities incl. tensor coefficients, 100 triangle pairs")


if __name__ == "__main__":
    main()
