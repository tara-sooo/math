"""Finite checks for ROUND-84 through ROUND-88. Python 3.10+, no -O.

The one-stack tests use exact rational rotations parametrized by tan(u/2)=1/k.
They test the polygon construction without rounding, not an identification
of those test angles with pi/n. The n-dependent counts are integer tests.
"""
from collections import Counter
from fractions import Fraction as Q
from math import gcd


def add(a, b):
    return a[0] + b[0], a[1] + b[1]


def move(path, v):
    return [add(a, v) for a in path]


def trace(start, steps):
    path = [start]
    for v in steps:
        path.append(add(path[-1], v))
    return path


def rectangle(x, y, width, height):
    assert width > 0 and height > 0
    return [(x, y), (x+width, y), (x+width, y+height), (x, y+height)]


def edges(poly):
    return list(zip(poly, poly[1:] + poly[:1]))


def cross(a, b, c):
    return (b[0]-a[0])*(c[1]-a[1]) - (b[1]-a[1])*(c[0]-a[0])


def meets(a, b, c, d):
    for axis in (0, 1):
        if max(min(a[axis], b[axis]), min(c[axis], d[axis])) > min(
                max(a[axis], b[axis]), max(c[axis], d[axis])):
            return False
    return (cross(a, b, c)*cross(a, b, d) <= 0 and
            cross(c, d, a)*cross(c, d, b) <= 0)


def area2(poly):
    return sum(cross((0, 0), a, b) for a, b in edges(poly))


def simple(poly):
    assert len(set(poly)) == len(poly) >= 3
    es = edges(poly)
    for i, (a, b) in enumerate(es):
        c = es[(i+1) % len(es)][1]
        if cross(a, b, c) == 0:
            assert sum((b[k]-a[k])*(c[k]-b[k]) for k in (0, 1)) > 0
        for j in range(i+2, len(es)):
            if i or j+1 != len(es):
                assert not meets(a, b, *es[j])


def check_tiling(box, polys):
    # Positive, simple polygons, cancel the oriented boundary as a 1-chain.
    # Collinear edges can have different subdivisions. Winding numbers give
    # multiplicity 1 inside and 0 outside, away from all supporting lines.
    change = Counter()
    assert sum(map(area2, polys)) == area2(box)
    for poly in polys + [box[::-1]]:
        simple(poly)
        assert area2(poly) != 0
        for (x, y), (s, t) in edges(poly):
            dx, dy = s-x, t-y
            div = gcd(dx, dy)
            dx, dy = dx//div, dy//div
            if dx < 0 or (dx == 0 and dy < 0):
                dx, dy = -dx, -dy
            line = dx, dy, dx*y-dy*x
            change[line, x, y] += 1
            change[line, s, t] -= 1
    assert all(area2(poly) > 0 for poly in polys)
    assert not any(change.values())


def rational_arcs(k, maximum):
    # Unit = R**(2*maximum+1). exp(i*u)=(k+i)^2/R, R=k^2+1.
    R = k*k + 1
    unit = R**(2*maximum+1)
    d = 4*k*(unit//R)
    X, Y = k*k-1, 2*k
    C, S = X*X-Y*Y, 2*X*Y
    a, b = d, 0
    steps = []
    for j in range(maximum):
        x, y = a*C-b*S, a*S+b*C
        assert x % (R*R) == y % (R*R) == 0
        a, b = x//(R*R), y//(R*R)
        assert a > 0 and b > 0 and a*a+b*b == d*d
        steps.append((a, b))
    return unit, d, steps


def check_stack(k, p, rs, copies):
    assert p <= min(rs) and copies > 0
    U, d, steps = rational_arcs(k, max(rs))
    e = (d, 0)
    left = [(-x, y) for x, y in steps[:p][::-1]]
    rights = [steps[:r][::-1] for r in rs]
    ell = trace((0, 0), left)[-1]
    T = d-ell[0], -ell[1]
    W, c = copies*T[0], -copies*T[1]
    path = []
    for j, r in enumerate(rights):
        path += (left if j else []) + r
    D, H = trace((0, 0), path)[-1]
    F, J = H+3*c, 2*H+12*c
    A = d
    assert A+D+W < U and 0 < F < U
    main = []
    for j in range(copies):
        base = A-ell[0]+j*T[0], 2*c-ell[1]+j*T[1]
        for r in rights:
            lp = trace(base, left+r)
            rp = trace(add(base, e), r+left)
            main.append(rp + lp[::-1])
            base = lp[-1]
    V = W*H + (D+d)*c
    assert sum(map(area2, main)) == 2*V

    # Cut the five unmodified stock rectangles. Verify each source partition
    # before mapping the pieces into the target.
    extra = []
    sizes = []

    def stock(box, data):
        check_tiling(box, [poly for poly, _ in data])
        sizes.append((box[1][0]-box[0][0], box[2][1]-box[0][1]))
        extra.extend(move(poly, v) for poly, v in data)

    origin = (0, 0)
    f = [(A, c)] + trace((A, 2*c), path) + [(A+D, F)]
    stock(rectangle(0, c, U-W, F-c), [
        ([(0, c)] + f + [(0, F)], origin),
        ([(U-W, c), (U-W, F)] + f[::-1], (W, -c))])
    stock(rectangle(0, 0, A, c), [(rectangle(0, 0, A, c), origin)])
    width = U-A-D-W
    stock(rectangle(0, 0, width, c), [
        (rectangle(0, 0, width, c), (A+D+W, F-c))])
    bottom = ([(-x, -y) for x, y in left[::-1]] + [e])*copies
    cut = trace((0, 2*c), bottom[:-1])
    assert cut[-1] == (W-d, c)
    stock(rectangle(0, 0, W-d, 3*c), [
        ([(0, 0), (W-d, 0)] + cut[::-1], (A, 0)),
        (cut + [(W-d, 3*c), (0, 3*c)], (A+D+d, F-3*c))])
    stock(rectangle(0, 0, d, 2*c), [
        (rectangle(0, 0, d, c), (A+W-d, 0)),
        (rectangle(0, c, d, c), (A+D, F-2*c))])
    assert len(extra) == 8 and len(sizes) == 5
    assert all(0 < w < U and 0 < h < U for w, h in sizes)
    assert F+sum(h for w, h in sizes) == J
    assert sum((U+w)*h for w, h in sizes) == U*J-V
    check_tiling(rectangle(0, 0, U, F), main+extra)
    # R87. Prepare the same five source rectangles in a single band.
    slots = [(0, 0), (U-d, 2*c), (0, F-c), (U-W, 0), (U-d, 0)]
    leftover = [(U-W-D-d, F-c, D+d, c), (U-W, 3*c, W, H)]
    stock_tiles = [rectangle(x, y, w, h)
                   for (x, y), (w, h) in zip(slots, sizes)]
    stock_tiles += [rectangle(*box) for box in leftover]
    check_tiling(rectangle(0, 0, U, F), stock_tiles)
    assert sum(w*h for _, _, w, h in leftover) == V
    assert F+sum(h for _, _, _, h in leftover) == 2*H+4*c
    for _, _, w, h in leftover:
        assert max(4*w, 4*h) <= U and 4*h < U
        # Width of the complementary rectangle is U-w. If s > (U-w)/U,
        # the t=1 cut lies between x=(U-w)/U and x=2*(U-w)/U.
        if U*U-h*h > (U-w)**2:
            assert U**4 < 4*(U-w)**2*(U*U-h*h)
    return H, c


def groups(total, count):
    size, rem = divmod(total, count)
    yield size, count-rem
    if rem:
        yield size+1, rem


def levels(n):
    # No arrays proportional to n. Compute multiplicities of consecutive
    # equal children directly. Use pi < 22/7 for the width and height bounds.
    pi = Q(22, 7)
    m = n//2
    b = start = 4096 + m % 2
    L = (m+b)//2
    assert L//b >= 4096
    assert sum((2*s-1)*t for s, t in groups(L, b)) == m
    count = chain_count = depth = 0
    total_height = Q(0)
    while True:
        lo, hi = L//b, (L+b-1)//b
        cap = b//64
        final = hi <= cap
        q0 = min(cap, lo//64)
        children = Counter()
        num = 0
        for size, copies in groups(L, b):
            q = size if final else q0
            assert 64 <= q <= cap and size <= Q(n, b)
            assert 2*(2*size-1)*4 < 2*n
            rest = size
            for z, mult in groups(size, q):
                children[z] += copies*mult
                take = min(mult, (rest-1)//z)
                if not take:
                    continue
                assert rest-take*z >= z
                rest -= take*z
                count += copies*take
                num += 1
                assert 2*z <= Q(4*size, q)
                assert 2*b*size <= n and max(2*pi*q/b+2*pi/n, 4*pi/q) < Q(1, 4)
                assert 4*pi*q/b + 8*pi/q < Q(3, 4)
                upper = 32*pi*pi*q/(b*b) + 384*pi*pi/(b*q*q)
                assert upper < Q(6, b)
                total_height += upper
            assert rest == (size+q-1)//q
        assert max(children) - min(children) <= 1 and 1 <= num <= 4
        assert sum(s*t for s, t in children.items()) == L
        chain_count += num
        depth += 1
        if final:
            assert children == {1: L}
            break
        assert sum(children.values()) == b*q0
        assert min(children) >= 64
        if q0 == cap:
            assert 128*q0 >= b
        else:
            assert max(children) <= 129 <= b*q0//64
        b *= q0
    assert total_height < Q(1, 4)
    assert count == L-start == (m-start)//2
    assert chain_count <= 4*depth
    return depth, chain_count


def test_family(a):
    Q0 = 2**20
    roots = 64*Q0+2
    N = Q0**(2**a-1)
    n = 2*roots*(2*N-1)+1
    assert n % 8 == 5 and 2*roots*N < n < 4*roots*N
    assert 1152*n > 2**(20*2**a)
    assert 1152*288*n*n < 2**77*N*N
    assert 4*20 > 77
    b, size, pieces = roots, N, 0
    for j in range(a):
        q = Q0**(2**j)
        assert 64 <= q <= b//64 and not size % q
        assert b * size == roots*N
        pieces += b*(q-1)
        size //= q
        b *= q
    assert size == 1 and pieces == roots*(N-1)
    assert pieces + roots//2 == 2*((n-5)//8)+1


def test_heavy_paths():
    # Exercise every possible succession of larger children at small N.
    # Group nodes having the same smaller child together (no repeated Y).
    def visit(size, path):
        if size > 1:
            return sum(visit(size-x, path+(x,))
                       for x in range(1, size//2+1))
        N = 1+sum(path)
        n = 16*N+1
        xs = sorted(set(path), reverse=True)
        assert xs[-1] == 1
        for M in range(2, N+1):
            assert 288*n*sum(x for x in xs if 2*x <= M) >= M*M
        s = sum(xs)
        for x in xs[:-1]:
            assert 1152*n*(s-x) >= s*s
            s -= x
        return 1
    return sum(visit(N, ()) for N in range(2, 17))


def main():
    if not __debug__:
        raise SystemExit("Enable assertions")
    for m in range(1, 10001):
        assert (2*m-2 > 4*(2*m+4)-(8*m+5)) == (m >= 7)
    print("R84 threshold checked through m=10000")
    kinds = Counter()
    for p, rs in [(1,[1]), (3,[3]), (1,[1,3,1]), (3,[5,3,7]),
                  (1,[5,1,3]), (3,[9,5,3]), (5,[7,5,5,9])]:
        for copies in (1, 2, 5, 11):
            H, c = check_stack(2048, p, rs, copies)
            kinds[(H > c)-(H < c)] += 1
    assert set(kinds) == {-1, 0, 1}
    print("R85/87 exact rational tilings (H<c, H=c, H>c)",
          *(kinds[k] for k in (-1, 0, 1)))
    cases = [2**k+r for k in range(28, 180, 3) for r in range(-4, 4)]
    cases += [8*2**k+5 for k in (32, 64, 128, 512, 1024, 4096)]
    results = [levels(n) for n in cases]
    print("R86/87 integer schedules", len(results), "largest depth and groups",
          max(d for d, g in results), max(g for d, g in results))

    for a in range(1, 10):
        test_family(a)
    print("R88 family parameters 1..9, heavy paths", test_heavy_paths())


if __name__ == "__main__":
    main()
