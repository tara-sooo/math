"""Exact checks for ROUND-101 to ROUND-103. Python 3.10+, SymPy.

This checks identities and finite instances. It does not search all
polygonal dissections. Run with assertions enabled.
"""
from collections import defaultdict
from itertools import product
from math import gcd, lcm

from sympy import I, Matrix, cancel, conjugate, expand, im, re, symbols


def square_radii():
    # Half the side is 1. On |z|=r, z^(-2n) is conjugate(z)^(2n)
    # divided by a common factor. Work with pairs of Python integers.
    def mul(a, b):
        x, y = a
        p, q = b
        return x*p-y*q, x*q+y*p

    def power(a, m):
        ans = (1, 0)
        while m:
            if m % 2:
                ans = mul(ans, a)
            m //= 2
            a = mul(a, a)
        return ans

    cases = 0
    for n in range(3, 102, 2):
        for x, y in product(range(-5, 6), repeat=2):
            values = defaultdict(lambda: [0, 0])
            for j, (u, v) in enumerate(((1, 1), (-1, 1), (-1, -1), (1, -1))):
                a, b = x+u, y+v
                r2 = a*a+b*b
                if r2:
                    s, t = power((a, -b), 2*n)
                    values[r2][0] += (-1)**j*s
                    values[r2][1] += (-1)**j*t
            assert any(s or t for s, t in values.values())
            cases += 1
    a = symbols("a", real=True)
    xi, eta = (a+I)/(a-I), (a+2+I)/(a+2-I)
    assert cancel((eta+1)/(eta-1)-(xi+1)/(xi-1)+2*I) == 0
    return cases


def prime_factors(n):
    p = 3
    while p*p <= n:
        if n % p == 0:
            yield p
            while n % p == 0:
                n //= p
        p += 2
    if n > 1:
        yield n


def opposite_units(n, p):
    q = n//p
    if p == 3:
        if q % 3 == 1:
            u, v = q-2, 3*q-2
        else:
            u, v = 1, 1+2*q
    else:
        u = 1
        v = next(j for j in (1+(p-1)*q, 1+(p-2)*q) if gcd(j, p) == 1)
    assert 0 < 2*u < n < 2*v < 2*n
    assert (v-u) % q == 0
    assert gcd(n, u*v) == 1
    return u, v


def lifts():
    count = tests = 0
    for m in range(1, 10001):
        n = 8*m+5
        for p in prime_factors(n):
            opposite_units(n, p)
            count += 1
        if m > 100:
            continue
        # Construct the actual exponents from the shared residue.
        for t in range(2, 202):
            if t % n == 0:
                continue
            M = lcm(4, t)
            d = gcd(n, M)
            p = next(prime_factors(n//d))
            u, v = opposite_units(n, p)
            common = next(x for x in range(1, M, 4)
                          if (x-u) % d == 0 and gcd(x, M) == 1)

            def lift(y):
                j = ((common-y)//d * pow(n//d, -1, M//d)) % (M//d)
                return y+n*j

            i, j = lift(u), lift(v)
            assert i % M == j % M == common and i % 4 == 1
            assert gcd(i*j, lcm(M, n)) == 1
            assert 2*(i % n) < n < 2*(j % n)
            tests += 1
    return count, tests


def determinant():
    c, s0, s1, a0, a1, b0, b1, t0, t1 = symbols(
        "c s0 s1 a0 a1 b0 b1 t0 t1")
    # Pairs are coefficients of 1,L with L^2=c.
    def times(x, y):
        a, b = x
        u, v = y
        return a*u+c*b*v, a*v+b*u

    s, a, b, t = (s0, s1), (a0, a1), (b0, b1), (t0, t1)
    x, u = times(s, a), times(s, b)
    y, v = times(x, t), times(u, t)
    norm = s0**2-c*s1**2
    d = a0*b1-a1*b0
    assert expand(x[1]*v[1]-y[1]*u[1]+norm*d*t1) == 0

    C, S, eps, k = symbols("C S eps k")
    hx = Matrix(b)*C
    hy = (Matrix(a)-Matrix(b)*C)*C/S
    omega_h = Matrix.hstack(hx, hy).det()
    omega_z = Matrix.hstack(Matrix([0, 1]), k*Matrix([c*t1, t0])).det()
    assert cancel(omega_h+C**2*d/S) == 0
    assert expand(omega_z+k*c*t1) == 0
    # Multiply by the right hand side of (2), which equals 1.
    ratio = omega_z/omega_h
    assert cancel(ratio*(2*eps*C*norm*d*t1)-2*eps*k*c*S/C*norm*t1**2) == 0

    p, q, r, m = symbols("p q r m", real=True)
    linear = Matrix([[p+r, -q+m], [q+m, p-r]])
    assert expand(linear.det()-(p*p+q*q-r*r-m*m)) == 0


def endpoint_algebra():
    x, y, h, a, b, k, u, v = symbols("x y h a b k u v", real=True)
    X, Y, H = x+I*a, y+I*b, h+I*k
    norm = lambda z: expand(z*conjugate(z))

    def area(z, w):
        return im(conjugate(z)*w)

    change = norm(H-X)-norm(H-Y)-norm(X)+norm(Y)
    assert expand(change-2*re(conjugate(H)*(Y-X))) == 0
    assert expand(area(H-X, H-Y)-area(X, Y)+area(H, Y-X)) == 0
    # A reflection exchanges the two classes and reverses endpoint order.
    w = u+I*v
    assert expand(-area(w*Y, w*X)-norm(w)*area(X, Y)) == 0
    assert expand(norm(w*X)-norm(w*Y)-norm(w)*(norm(X)-norm(Y))) == 0
    r, s, p, q = symbols("r s p q", real=True)
    M = Matrix([[I*r, p+I*q], [-p+I*q, I*s]])
    V = Matrix([X, Y])
    assert M.H == -M
    assert expand(re((V.H*M*V)[0])) == 0
    # The single direction class gives a real binary quadratic form.
    N = Matrix([[r, s], [p, q]])
    J = Matrix([[-2*p, r-q], [r-q, 2*s]])/4
    Z = Matrix([x, y])
    assert expand((Z.T*J*Z)[0]+Matrix.hstack(Z, N*Z).det()/2) == 0
    P = Matrix([[x, y], [a, b]])
    assert expand((P.T*J*P).det()-P.det()**2*J.det()) == 0


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Enable assertions")
    print("R101 square tests", square_radii())
    print("R102 opposite units and joint lifts", lifts())
    determinant()
    endpoint_algebra()
    print("R102 determinants and R103 endpoint identities OK")
