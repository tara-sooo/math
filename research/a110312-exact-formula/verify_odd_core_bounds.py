"""Finite checks for R78–83. Use Python 3.10+ without -O.

We check arithmetic, degree bounds and reduced length cases. We do not
construct a dissection or verify the underlying geometric/topological lemmas.
"""
from collections import Counter
from fractions import Fraction as Q
from itertools import permutations, product
from math import gcd


def phi(n):
    result, m = n, n
    p = 2
    while p * p <= m:
        if m % p == 0:
            result -= result // p
            while m % p == 0:
                m //= p
        p += 1
    return result if m == 1 else result - result // m


def arithmetic():
    cases = small_ratio = 0
    examples = {}
    for n in [*range(11, 512, 4), 2187]:
        units = [a for a in range(1, n) if gcd(a, n) == 1]
        assert len(units) == phi(n)
        for h in range(3, n + 1, 2):
            if n % h:
                continue
            cases += 1
            r, rem = divmod(phi(n), phi(h))
            assert not rem
            all_counts = Counter(a % h for a in units)
            lower = Counter(a % h for a in units if 2 * a < n)
            assert len(all_counts) == phi(h) and set(all_counts.values()) == {r}
            assert all(lower[b] + lower[h - b] == r for b in all_counts)
            s = max(lower.values())
            assert 2 * s >= r and (s == 1) == (h == n)
            if r == 2:
                small_ratio += 1
                assert n == 3 * h and h % 3
                b = h % 3
                assert 2 * (b + h) < n and gcd(b * (b + h), n) == 1
            if h == 3 and n in (27, 243, 2187):
                a0 = (s + 2) // 2
                g = max(2 * a0, 4 * (s - 1))
                p = 2 + a0
                examples[n] = (s, p, max(2 * p, g + 4, g + 2))
        if 3 * phi(n) >= 2 * n:
            assert 2 * ((n - 1) // 3) < phi(2 * n) == phi(n)
    assert examples == {27: (5, 5, 20), 243: (41, 23, 164),
                        2187: (365, 185, 1460)}
    print("R78-80 (n,h)", cases, "r=2", small_ratio, "examples", examples)


def widths():
    # Twice the height is integral. Odd heights use the square variables.
    count = 0
    for a in range(-12, 13):
        for b in range(a, 13):
            lo, hi = a // 2, (b + 1) // 2
            w, v = b // 2 - lo, hi - (a + 1) // 2
            assert w + v == b - a and abs(w - v) <= 1
            for q in range(a, b + 1):
                assert 0 <= q // 2 - lo <= w
                assert 0 <= hi - (q + 1) // 2 <= v
                count += 1
    # Count the allowed shifts for small degree lists, including w >= N.
    for N in (4, 8):
        for rank in range(2, 6):
            for ws in product(range(N + 2), repeat=rank):
                if sum(max(N - w, 0) for w in ws) <= 2 * N:
                    assert sum(ws) >= N * (rank - 2)
                    assert max(ws) * rank >= N * (rank - 2)
    # R82. Column bounds for a determinant with three independently chosen rows.
    for r1, r2 in product(range(1, 8), repeat=2):
        rows = [(r, r - 1, r - 1) for r in (1, r1, r2)]
        for perm in permutations(range(3)):
            assert sum(row[j] for row, j in zip(rows, perm)) == r1 + r2 - 1
    for rs in product((0, 1), repeat=3):
        rows = [(range(r + 1), range(r), range(-1, r + 1)) for r in rs]
        for perm in permutations(range(3)):
            for term in product(*(row[j] for row, j in zip(rows, perm))):
                assert -1 <= sum(term) <= 2
    print("R79/82 normalized exponents", count, "shift and determinant checks OK")


def angles():
    # R80. n=11, using 3.14 < pi < 22/7 and sqrt(3) < 26/15.
    assert Q(57, 100) < 2 * Q(314, 100) / 11 < 2 * Q(22, 7) / 11 == Q(4, 7)
    assert Q(57, 100) - Q(4, 7) ** 3 / 6 > Q(288, 539)
    assert 2 / (11 * Q(288, 539)) == Q(7, 12) ** 2
    assert Q(26, 15) ** 2 > 3
    assert Q(3, 2) * Q(26, 15) * Q(7, 12) ** 2 < 1 - Q(3, 7) ** 2 / 2
    assert 3 * Q(22, 7) / 22 == Q(3, 7)
    print("R80 rational bounds OK")


def words(size, first, last):
    for middle in product("ABCD", repeat=size - 2):
        w = first + "".join(middle) + last
        if all(a != b for a, b in zip(w, w[1:])):
            yield w


def short_returns():
    # For M <= 10 the two odd y counts and four exterior owners force
    # M=10, four owners only. Recheck every labeled pair of paths.
    counts, final_squares = Counter(), []
    for nx in (4, 6, 8):
        for x, y in product(words(nx, "A", "C"), words(10 - nx, "B", "D")):
            if sorted(Counter(x + y).values()) != [2, 2, 3, 3]:
                continue
            if any(x.count(i) % 2 for i in "ABCD"):
                continue
            counts[nx] += 1
            if nx == 4:
                assert x == "ACAC"
                continue
            # Each X owner has a single height. S-interior edges propagate it.
            low = set("AC")
            for _ in range(4):
                for j in range(1, nx - 1, 2):
                    edge = set(x[j:j+2])
                    if edge & low:
                        low.update(edge)
            if low == set(x):
                # Width >1 requires at least 3 long edges, one of which is
                # internal in S and may have height different from 1/2.
                possible = {i for i in y[1:-1] if (x + y).count(i) >= 3}
                assert len(possible) <= 1 and 1 in Counter(y).values()
                continue
            assert nx == 8 and low == set("AC") and y == "BD"
            # The remaining case has a common non-exterior height at B,D.
            # f_B and f_D have opposite slopes and agree at 1/2.
            h_edges = [set(x[j:j+2]) for j in range(0, nx, 2)]
            if any(e == set("BD") for e in h_edges):
                continue
            if any(len(set.union(*(e for e in h_edges if i in e)) - {i}) > 1
                   for i in "AC"):
                continue
            assert x[:4] == x[4:]
            final_squares.append(x)
    assert set(counts) == {4, 6, 8}
    assert sorted(final_squares) == ["ABDCABDC", "ADBCADBC"]
    print("R81 labeled return pairs", dict(counts), "squares", final_squares)


def profiles(left, i=0, previous=(0, 0)):
    # Label horizontal exterior owners 0,1 and vertical ones 2,3.
    # Any other owners have no exterior edge. Sort only these last owners.
    if left == 0:
        if i >= 4:
            yield ()
        return
    if left < 2 * max(1, 4 - i):
        return
    for total in range(2, left + 1):
        for x in range(0, total + 1, 2):
            y = total - x
            if (i < 2 and not x) or (2 <= i < 4 and not y):
                continue
            if i >= 4 and (x, y) < previous:
                continue
            for tail in profiles(left - total, i + 1, (x, y)):
                yield ((x, y),) + tail


def count_cases():
    # Necessary counts, without realizing the two return words.
    remaining = []
    tested = 0
    for m in (8, 10, 12, 14):
        for ps in profiles(m):
            tested += 1
            xs, ys = zip(*ps)
            X, Y = sum(xs), sum(ys)
            if 2 * max(xs) > X or 2 * max(ys) > Y or not any(y % 2 for y in ys):
                continue
            if X == 4:  # square of a two-letter path
                continue
            if 1 in ys:
                if sum(x >= 4 for x in xs) < 2:
                    continue
                if any(x + y == 2 for x, y in ps[:4]):
                    if any(y == 1 and x < 6 for x, y in ps):
                        continue
                remaining.append(ps)
            else:
                if Y == 6:  # cube of a two-letter path
                    assert sorted(y for y in ys if y) == [3, 3]
                    continue
                assert (X, Y) == (6, 8)
                assert sorted(x for x in xs if x) == [2] * 3
                assert sorted(y for y in ys if y) == [2, 3, 3]
                # Section 6. Three distinct Y levels need an X edge.
                if any(y == 3 and not x for x, y in ps):
                    continue
                assert len(ps) == 4 and (0, 2) in ps[:4]
                # The two triples each contribute one at -1/2, 1/2, 3/2.
                # The remaining exterior Y pair must have different levels.
                for second in (-1, 3):
                    levels = Counter([-1, 1, 3] * 2 + [1, second])
                    assert any(v % 2 for v in levels.values())
    assert remaining == [((4, 0), (4, 0), (2, 1), (2, 1))]
    print("R82 profiles", tested, "remaining", remaining)


def last_profiles():
    # R83. The diameter bound for the two owners of a reflected return.
    D = Q(6, 5)
    assert (D - 1)**2 + D**2 - 1 == Q(12, 25) < 1
    # A nonzero support inside {l,l+1} invariant under q -> 1-q.
    assert [l for l in range(-8, 9)
            if {l, l+1} == {1-l, -l}] == [0]
    # Four X steps with two different heights including the exterior one.
    walks = 0
    for steps in product((-1, 1), repeat=4):
        if sum(steps):
            continue
        t = 0
        levels = []
        for step in steps:
            levels.append(2*t + step)
            t += step
        if len(set(levels)) < 2:
            continue
        walks += 1
        assert set(Counter(levels).values()) == {2}
        assert 2 * (levels.count(levels[0]) - 1) < 4
    assert walks == 4
    # Adjacent pairs, 6,6,2,2. Name the two wide owners' occurrences
    # 0,1 and 2,3 at one level. The narrow owner contributes 4,5.
    # All H pairings must preserve direction, as do both S pairings.
    def matchings(labels):
        if not labels:
            yield []
            return
        first = labels[0]
        for j, second in enumerate(labels[1:], 1):
            if first // 2 != second // 2:
                for tail in matchings(labels[1:j] + labels[j+1:]):
                    yield [(first, second)] + tail
    checked = 0
    for h in matchings(list(range(6))):
        for s in matchings(list(range(4))):
            same = {4}
            for _ in range(6):
                for i, j in h+s:
                    if i in same or j in same:
                        same.update((i,j))
            assert 5 in same
            checked += 1
    assert checked == 16
    print("R83 walks", walks, "paired direction constraints", checked)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Assertions are required")
    arithmetic()
    widths()
    angles()
    short_returns()
    count_cases()
    last_profiles()
