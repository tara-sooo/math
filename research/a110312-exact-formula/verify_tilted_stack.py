"""Exact checks of the tilted arrangement. Python 3.10+, run without -O.

The geometry uses rational points of the unit circle, tan(u/2) = 1/k.
The schedule and family checks use integers, not this substitution.
"""
from collections import Counter
from fractions import Fraction as Q
from itertools import product

from verify_lens_stack import add, area2, check_tiling, move, rectangle, trace


def vectors(k, m):
    R = k*k+1
    U = 4*R**(m+1)
    d = 4*k*(U//R)
    a, b = k*k-1, 2*k
    x, y = d, 0
    v = {0: (x, y)}
    for j in range(1, m+1):
        x, y = a*x-b*y, b*x+a*y
        assert x % R == y % R == 0
        x, y = x//R, y//R
        assert x > 0 and y > 0 and x*x+y*y == d*d
        v[j], v[-j] = (x, y), (x, -y)
    return U, v


def check_tilt(k, p, rs, copies):
    """Build actual K(a,b) in each orientation from its two defining paths."""
    assert p % 2 and 1 <= p <= min(rs) and copies > 0
    U, v = vectors(k, p+2*max(rs))
    z, tau = v[p]
    cap = [v[i] for i in range(p, -p-1, -2)]
    arc = trace((0, 0), cap)
    w, zero = arc[-1]
    h = max(y for x, y in arc)
    W = copies*w
    assert 0 < z < w and not zero and 4*W <= U
    path = [(0, h)]
    used = []
    mains = []
    mass_height = 0
    largest = 0
    for r in rs:
        delta = z+sum(v[i][0] for i in range(p+2*r, p, -2))
        sign = -1 if path[-1][0] > delta else 1
        assert sign in (-1, 1) and r % 2
        used.append(sign)
        path.append(add(path[-1], (sign*z, tau)))
        base = path[-1]
        side = [(sign*v[i][0], v[i][1])
                for i in range(p+2*r, p, -2)]
        path.extend(trace(base, side)[1:])
        X, Y = trace((0, 0), side)[-1]
        assert Y*z > abs(X)*tau and Y > h
        largest = max(largest, abs(X)+z)
        mass_height += Y+tau
        # The smaller child is cut on the right if sign is negative.
        # Before rotating, K(a,b) has edges (-2,-4,..,-2a), 0, (2b,..,2).
        a, b = (p, r) if sign == 1 else (r, p)
        tilt = sign*p
        left = [v[tilt-2*i] for i in range(1, a+1)]
        right = [v[tilt+2*i] for i in range(b, 0, -1)]
        first = base if sign == 1 else path[-1]
        lo = trace(first, left+[v[tilt]]+right)
        hi = trace(first, right+[v[tilt]]+left)
        assert lo[-1] == hi[-1]
        assert lo[-1] == add(path[-1] if sign == 1 else base, (w, 0))
        for c in range(copies):
            mains.append(move(lo[:-1]+hi[:0:-1], (c*w, 0)))

    D, top = path[-1]
    B = mass_height
    F = B+3*h
    assert top == h+B
    assert all(0 < x < U-W for x, y in path[1:])
    assert max(x for x, y in path) <= 2*largest
    assert sum(map(area2, mains)) == 2*W*B
    f = path + [(D, F)]
    left = f + [(0, F)]
    right = [(0, 0), (U-W, 0), (U-W, F)] + f[::-1]
    check_tiling(rectangle(0, 0, U-W, F), [left, right])
    bottom = trace((0, B+h), cap*copies)
    lo = [(0, 0), (W, 0)] + bottom[::-1]
    hi = bottom + [(W, F), (0, F)]
    check_tiling(rectangle(0, 0, U, F), [lo, hi, move(left, (W, 0)),
                                       move(right, (W, 0))])
    J = F+B
    extra = [move(left, (0, B)), move(right, (W, B)), lo, move(hi, (D, B)),
             rectangle(W, 0, U-W, B)]
    check_tiling(rectangle(0, 0, U, J), [move(P, (0, B)) for P in mains]+extra)
    assert U*F+(U-W)*B == U*J-W*B and 4*B < U
    return tuple(used)


def try_arcs():
    count = 0
    kinds = set()
    for p, rs in [(1,[1]), (3,[3]), (1,[1,3,1]), (3,[5,3,7]),
                  (1,[1,9]), (3,[9,5,3]), (5,[7,5,5,9]),
                  (1,[1]*9), (1,[9,7,5,3,1]), (3,[15,11,7,3])]:
        for copies in (1, 2, 5):
            for k in (1536, 2048, 3072):
                signs = check_tilt(k, p, rs, copies)
                kinds.update(zip(signs, signs[1:]))
                count += 1
    assert kinds == set(product((1, -1), repeat=2))
    return count


def split_parents(parents, x):
    out = Counter()
    pieces = 0
    for size, copies in parents.items():
        q, r = divmod(size, x)
        assert q >= 2
        out[x] += copies*(q-1)
        out[x+r] += copies
        pieces += copies*(q-1)
    return out, pieces


def schedule(n):
    pi = Q(22, 7)
    m = n//2
    b0 = 2**26+2+m%2
    L = (m+b0)//2
    assert 3*L <= n and L >= 2*b0
    v, rem = divmod(L, b0)
    parents = Counter({v: b0-rem})
    if rem:
        parents[v+1] += rem
    assert sum((2*s-1)*t for s, t in parents.items()) == m
    pieces = j = 0
    height = Q(0)
    while True:
        b, v, N = sum(parents.values()), min(parents), max(parents)
        assert v >= 2 and N < 2*v and 3*b*N <= 2*n
        q = b//(2**16*(j+1)**2)
        assert q >= 1024 and b > 2**(5*2**j)
        x = (v+q-1)//q
        children, t = split_parents(parents, x)
        assert min(children) == x and max(children) < 2*x
        assert 0 < t < 2*b*q and sum(children.values()) == b+t
        assert sum(s*c for s, c in children.items()) == L
        assert 4*(2*N-1) < n
        assert 4*(4*N*pi/n) < 1  # applies to W and R
        volume_height = t*16*pi*pi*N*N/(n*n)
        assert 5*volume_height < 80*pi*pi*q/b
        height += 5*volume_height
        pieces += t
        if x == 1:
            assert children == {1: L}
            break
        assert 3*(b+t) >= b*q and b+t >= 4*b
        assert (b+t)*2**19*(j+1)**2 >= b*b
        parents = children
        j += 1
    assert 4*height < 1 and pieces == L-b0 == (m-b0)//2
    return j+1


def try_schedules():
    cases = [2**k+r for k in range(31, 256, 3) for r in range(-4, 4)]
    cases += [2**k+r for k in (512, 1024, 4096, 8192) for r in (0, 5)]
    for parity in (0, 1):
        b = 2**26+2+parity
        for v in (2, 1023, 1024, 1025, 2048, 2049):
            cases.extend(2*(2*(b*v+r)-b)+eps
                         for r in (0, 1, b-1) for eps in (0, 1))
    return len(cases), max(map(schedule, cases))


def main():
    if not __debug__:
        raise SystemExit("Enable assertions")
    print("R89 exact tilted tilings with all four sign transitions", try_arcs())
    print("R90 schedules and largest depth", *try_schedules())


if __name__ == "__main__":
    main()
