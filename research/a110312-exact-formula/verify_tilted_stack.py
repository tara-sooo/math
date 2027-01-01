"""Exact checks of the tilted arrangement. Python 3.10+, run without -O.

The geometry uses rational points of the unit circle, tan(u/2) = 1/k.
The schedule and family checks use integers, not this substitution.
"""
from collections import Counter
from fractions import Fraction as Q
from itertools import product
from math import lcm

from verify_lens_stack import add, area2, check_tiling, edges, move, rectangle, trace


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


def clip(poly, a, b, c):
    """Intersect a convex polygon with a*x+b*y<=c."""
    out = []
    for p, q in edges(poly):
        s = a*p[0]+b*p[1]-c
        t = a*q[0]+b*q[1]-c
        if s <= 0:
            out.append(p)
        if s*t < 0:
            out.append(tuple(x+Q(s, s-t)*(y-x) for x, y in zip(p, q)))
    if len(out) < 3 or area2(out) == 0:
        return []
    return out


def rectangular_pieces(U, S, H, w):
    """R87 section 1, inverse rotation and two independent foldings."""
    assert S*S+H*H == U*U and 4*H < U and 3*U <= 4*w < 4*U
    P = [(0, 0), (w, 0), (w+S, H), (S, H)]
    src, dst = [], []
    for j in range(3):
        strip = clip(clip(P, -1, 0, -j*w), 1, 0, (j+1)*w)
        for i in range(2):
            part = (clip(strip, S, H, U*U) if not i else
                    clip(strip, -S, -H, -U*U))
            if not part:
                continue
            dst.append(move(part, (-j*w, 0)))
            # The second coordinate is shifted up by w*H/U.
            src.append([(Q(S*x+H*y, U)-i*U, Q(-H*x+S*y+w*H, U))
                        for x, y in part])
            for (p, q), (r, s) in zip(edges(src[-1]), edges(dst[-1])):
                assert sum((x-y)**2 for x, y in zip(p, q)) == sum(
                    (x-y)**2 for x, y in zip(r, s))
            assert area2(src[-1]) == area2(dst[-1]) > 0
    assert 1 <= len(src) == len(dst) <= 4
    return src, dst


def exact_union(box, polys):
    # Rescale the whole dissection by one denominator, then use the
    # integer line and winding-number test from verify_lens_stack.
    scale = lcm(*(t.denominator for P in polys+[box] for p in P for t in p))

    def integer(P):
        return [(x.numerator*(scale//x.denominator),
                 y.numerator*(scale//y.denominator)) for x, y in P]

    check_tiling(integer(box), list(map(integer, polys)))


def check_all_pieces(U, B, W, F, D, lo, hi, left, f, mains):
    # Slightly widen the frame so sqrt(U**2-B**2) is rational, without
    # changing any main polygon. This tests the width-scaled version
    # of the lemma. Unit width is tested separately in check_tilt.
    k = (2*U+B-1)//B
    S = Q(B*(k*k-1), 2*k)
    width = Q(B*(k*k+1), 2*k)
    assert U <= width < U+2*B
    w = width-W
    right = [(0, 0), (w, 0), (w, F)] + f[::-1]
    ins, outs = rectangular_pieces(width, S, B, w)
    src = [lo, hi, move(left, (W, 0)), move(right, (W, 0))]
    dst = [lo, move(hi, (D, B)), move(left, (0, B)), move(right, (W, B))]
    src.extend(move(P, (0, F)) for P in ins)
    dst.extend(move(P, (W, 0)) for P in outs)
    assert len(src) == len(dst) <= 8
    exact_union(rectangle(0, 0, width, F+w*B/width), src)
    exact_union(rectangle(0, 0, width, F+B),
                dst+[move(P, (0, B)) for P in mains])


def test_folds():
    kinds = set()
    count = 0
    for k in (9, 12, 17, 30, 50):
        U, S, H = k*k+1, k*k-1, 2*k
        for w in ((3*U+3)//4, S-1, S, S+1):
            kinds.add((S > w)-(S < w))
            ins, outs = rectangular_pieces(U, S, H, w)
            exact_union(rectangle(0, 0, U, Q(w*H, U)), ins)
            exact_union(rectangle(0, 0, w, H), outs)
            count += 1
    assert kinds == {-1, 0, 1}
    return count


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
    check_all_pieces(U, B, W, F, D, lo, hi, left, f, mains)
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


def E(j):
    return 18*(3**j-1)+j


def depth(K):
    j = 0
    while K > E(j):
        j += 1
    return j


def family(K):
    # Track the actual powers of two and counts for manageable examples.
    start = 2**26+2
    N = 2**K
    n = 2*start*(2*N-1)+1
    assert n % 8 == 5 and n < N*2**29
    assert 64*256*n**3 < N**3*2**101
    pieces = 0
    groups = depth(K)
    for j in range(groups):
        b = start*2**E(j)
        S = 2**(K-E(j))
        q = 2**min(36*3**j+1, K-E(j))
        c, t = (b, q-1) if q >= 32 else (1, b*(q-1))
        assert S % q == 0 and q >= 2 and 2*b*S <= n
        assert 2**(15+2*j)*q <= b*b
        assert 4*c*2*(S//q)*44 < 7*n
        assert 3*2*S*44 < 7*n
        if q < 32:
            assert j+1 == groups and q <= 16
        pieces += t*c
    assert S == q and pieces == start*(N-1)
    return groups


def try_families():
    cases = set(range(1, 150))
    for k in range(1, 8):
        cases.update(E(k)+d for d in range(-2, 7))
        if k >= 2:
            cases.update(c*3**k for c in (12, 14, 16))
    for K in cases:
        g = family(K)
        if g >= 2 and 12*3**g <= K <= 16*3**g:
            assert K > 101*3**(g-2)
    common = []
    for a in range(1, 101):
        K = 20*(2**a-1)
        k = depth(K)
        if k >= 2 and 12*3**k <= K <= 16*3**k:
            assert K > 101*3**(k-2) and k < a
            common.append((a, k))
    assert common[:5] == [(3, 2), (6, 4), (9, 6), (12, 8), (17, 11)]
    for k in range(2, 201):
        assert E(k-1) < 12*3**k <= 16*3**k <= E(k)
    return len(cases), len(common)


def try_paths():
    # Group all visits at a given X. For testing the lower bound we
    # tighten n to the smallest integer permitted by the sum constraint
    # and n >= N. The test is independent of a particular polygon.
    from math import isqrt

    def visit(size, path):
        if size > 1:
            return sum(visit(size-x, path+((x, size-x),))
                       for x in range(1, size//2+1))
        N = sum(x for x, y in path)+1
        cost = Counter()
        for x, y in path:
            cost[x] += y*y
        n = max(N, 1+isqrt(max(cost.values())-1))
        xs = sorted(cost, reverse=True)
        assert xs[-1] == 1
        for M in range(2, N+1):
            assert 256*n*n*sum(x for x in xs if 2*x <= M) >= M**3
        s = sum(xs)
        for x in xs[:-1]:
            assert 2048*n*n*(s-x) >= s**3
            s -= x
        return 1

    return sum(visit(N, ()) for N in range(2, 17))


def main():
    if not __debug__:
        raise SystemExit("Enable assertions")
    print("R87 rectangle folds", test_folds())
    print("R89 exact tilted tilings, including all auxiliary pieces", try_arcs())
    print("R90 schedules and largest depth", *try_schedules())
    print("R91 exponents and common pairs through a=100", *try_families())
    print("R91 heavy paths", try_paths())


if __name__ == "__main__":
    main()
