"""Finite checks for ROUND-75, section 5. Python 3.10+, standard library.

Enumerate subgroups whose least positive representatives are all < n/2.
Such a subgroup need not be realizable by any polygonal dissection.
"""
from math import gcd, prod


def primes(n):
    p = 2
    while p*p <= n:
        if n % p == 0:
            yield p
            while n % p == 0:
                n //= p
        p += 1
    if n != 1:
        yield n


def positive_subgroups(n, units):
    # A generator is possible only if all its powers have the right sign.
    cyclic = {}
    for b in units:
        c, powers = b, {1}
        while c != 1 and 2*c < n:
            powers.add(c)
            c = c*b % n
        if c == 1:
            cyclic[b] = powers

    seen = {frozenset([1])}
    stack = list(seen)
    while stack:
        h = stack.pop()
        yield h
        for b, powers in cyclic.items():
            if b in h:
                continue
            g = frozenset(x*y % n for x in h for y in powers)
            if 2*max(g) < n and g not in seen:
                seen.add(g)
                stack.append(g)


def main():
    checked = 0
    for n in range(11, 512, 4):
        units = {x for x in range(1, n) if gcd(x, n) == 1}
        rad = prod(primes(n))
        phi = len(units)
        groups = list(positive_subgroups(n, units))
        for h in groups:
            assert 1 in h and h <= units and 2*max(h) < n
            assert all(x*y % n in h for x in h for y in h)
            r = len(h)
            assert len({x % rad for x in h}) == r
            assert len({a*x % n for a in (-2, -1, 1, 2) for x in h}) == 4*r
            assert 2*r*r < 5*(n-r)
            d, rem = divmod(phi, r)
            assert rem == 0 and d % (2*(n//rad)) == 0
            if len(list(primes(n))) == 1:
                assert gcd(6, r) == 1 and (rad-1) % r == 0
                assert all(pow(b, (rad-1)//2, rad) == 1 for b in h)
            checked += 1
        if n in (11, 19, 27):
            assert len(groups) == 1
        if n == 151:
            assert {1, 8, 19, 59, 64} in groups
        if n in (11, 19, 27, 151):
            print(n, sorted({len(h) for h in groups}))
    print("Subgroups checked:", checked)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O")
    main()
