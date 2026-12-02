from fractions import Fraction
from itertools import product
from random import Random


def ring_pump(x):
    n = len(x)
    for _ in range(n - 1):
        y = []
        for a, b in zip(x, x[1:] + x[:1]):
            plus, diff = (a + b) % 3, abs(a - b) % 3
            assert bool(plus or diff) == bool(a or b)
            y.append(plus if plus else diff)
        x = tuple(y)
    assert all(x) or not any(x)
    for a, b in zip(x, x[1:] + x[:1]):
        assert (a + b) % 3 == 0 or (a - b) % 3 == 0


def parity_step(x):
    return tuple(a ^ b for a, b in zip(x, x[1:] + x[:1]))


def parity_audit(x):
    n = len(x)
    d = n & -n
    predicted = all(x[i] == x[(i + d) % n] for i in range(n))
    for _ in range(n):
        x = parity_step(x)
    assert (not any(x)) == predicted


def transport_audit(rng):
    n = 7
    x = [rng.randrange(8) for _ in range(n)]
    t = rng.randrange(1, 5)
    s = rng.randrange(1, 5)
    y = x[:]
    for _ in range(t):
        y = [a + b if rng.randrange(2) else abs(a - b)
             for a, b in zip(y, y[1:] + y[:1])]
    lhs = sum(v ** s for v in y)
    rhs = Fraction(0)
    for i, a in enumerate(x):
        if not a:
            continue
        for j in range(t + 1):
            out = (i - j) % n
            den = sum(x[(out + k) % n] ** s for k in range(t + 1))
            rhs += Fraction(a ** s * y[out] ** s, den)
    assert lhs == rhs


if __name__ == '__main__':
    nr = np = 0
    for n in range(1, 9):
        for x in product(range(3), repeat=n):
            ring_pump(x)
            nr += 1
    for n in range(1, 13):
        for x in product(range(2), repeat=n):
            parity_audit(x)
            np += 1
    rng = Random(20261202)
    for _ in range(2000):
        transport_audit(rng)
    print(f'PASS mod-3 ring cases={nr}; parity cases={np}; exact transport cases=2000')
