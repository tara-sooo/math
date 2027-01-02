"""Signs of partial fixed-piece areas in ROUND-104 (Python 3.10+).

Integer and rational arithmetic only. No floating-point sign decisions.
The vectors encode numerator coefficients, not geometric placements.
"""
from fractions import Fraction as Q
from functools import cache
from itertools import product
from math import factorial, gcd


def prime_divisors(n):
    j = 3
    while j*j <= n:
        if n % j == 0:
            yield j
            while n % j == 0:
                n //= j
        j += 2
    if n != 1:
        yield n


def near_quarters(n, p):
    q = n//p
    for e in (1, 2, 3):
        r = (p-1)//2
        if (r-e) % 2:
            r += 1
        u, v = (r*q+e)//2, ((2*p-r)*q+e)//2
        if gcd(u*v, n) == 1:
            break
    assert e <= (3 if p == 3 else 2)
    assert (u-v) % q == 0 and gcd(u*v, n) == 1
    assert 0 < 2*u < n < 2*v < 2*n
    # Angular error <= pi/(2p)+e*pi/n < pi/3.
    assert max(abs(4*u-n), abs(4*v-3*n))*p <= n+2*e*p
    assert 3*(n+2*e*p) < 2*p*n


PI_SCALE = 10**24
PI_LOW = Q(3141592653589793238462643, PI_SCALE)
SCALE = 10**22


def check_pi():
    # Machin: pi = 16 atan(1/5) - 4 atan(1/239).
    def bracket(d):
        a = sum(Q((-1)**k, (2*k+1)*d**(2*k+1)) for k in range(20))
        return a, a+Q(1, 41*d**41)
    x, y = bracket(5)
    u, v = bracket(239)
    assert PI_LOW < 16*x-4*v < 16*y-4*u < PI_LOW+Q(1, PI_SCALE)
    assert Q(4**55, factorial(55)) < Q(1, PI_SCALE)


def sin_scaled(k, n):
    # Reduce |2*k/n| to <=1. Error from pi and Taylor is <2e-24.
    k %= n
    if 2*k > n:
        k -= n
    x = PI_LOW*Q(2*k, n)
    term = acc = x
    for j in range(1, 27):
        term *= -x*x / ((2*j)*(2*j+1))
        acc += term
    return (SCALE*acc)//1  # absolute error <2 in these integer units


def add(a, b):
    return tuple(x+y for x, y in zip(a, b))


def patterns(s):
    # Coefficients of sin(j*x) at odd j from 1 through s.
    indices = range(1, s+1, 2)

    def cap(n):
        return tuple(n*(j == 1)-(j == n) for j in indices)

    @cache
    def tree(n):
        # Half the actual coefficient for a lens.
        if n == 1:
            return {cap(1)}
        out = set()
        for p in range(1, n, 2):
            # Allow either rule even at internal nodes. Reversing the
            # three blocks does not change the area.
            for q in {1, n-2*p}:
                r = n-p-q
                if q < 1 or p > r:
                    continue
                delta = tuple(a-b-c-d for a, b, c, d in
                              zip(cap(n), cap(p), cap(q), cap(r)))
                for a, b, c in product(tree(p), tree(q), tree(r)):
                    v = add(add(a, b), c)
                    out.add(v)
                    out.add(add(v, delta))
        return out

    single = tree(s)
    roots = {tuple(2*(x+y) for x, y in zip(a, b))
             for a in single for b in single}
    return roots | {add(v, cap(s)) for v in roots}


def scan(n, p_list):
    s = (n-1)//4
    stock = patterns(s)
    units = [u for u in range(1, n) if gcd(u, n) == 1]
    sine = [sin_scaled(j, n) for j in range(n)]
    rows = [(u, [sine[u*j % n] for j in range(1, s+1, 2)]) for u in units]
    result = {}
    for p in p_list:
        q = n//p
        for with_parent in (True, False):
            survivors = cap_in = 0
            for mask in stock:
                if with_parent:
                    coef = tuple((n if i == 0 else 0)-t
                                 for i, t in enumerate(mask))
                else:
                    if not any(mask):
                        continue  # Lambda=0
                    coef = mask
                nz = [(j, x) for j, x in enumerate(coef) if x]
                tolerance = 2*sum(abs(x) for x in coef)
                signs = {}
                for u, row in rows:
                    value = sum(row[j]*x for j, x in nz)
                    assert abs(value) > tolerance
                    sign = value > 0
                    if signs.setdefault(u % q, sign) != sign:
                        break
                else:
                    survivors += 1
                    # The coefficient at s is odd iff the cap was selected.
                    cap_in += (mask[-1] % 2) ^ int(with_parent)
            result[p, with_parent] = survivors, cap_in
    return len(stock), result


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Enable assertions")
    count = 0
    for m in range(1, 10001):
        n = 8*m+5
        for p in prime_divisors(n):
            near_quarters(n, p)
            count += 1
    print("R104 pairs near quarter turns", count)
    check_pi()
    expected = {
        21: (18, {3: ((0, 0), (0, 0)), 7: ((0, 0), (0, 0))}),
        45: (1170, {3: ((3, 0), (9, 0)), 5: ((3, 0), (2, 0))}),
        69: (72558, {3: ((349, 25), (194, 0)), 23: ((0, 0), (0, 0))}),
    }
    for n, (want, ps) in expected.items():
        assert set(prime_divisors(n)) == set(ps)
        size, result = scan(n, ps)
        assert size == want
        for p, (inside, outside) in ps.items():
            assert result[p, True] == inside and result[p, False] == outside
        print("n", n, "patterns", size, "survivors / cap included", result)
