"""Enumerate local boundary data for ROUND-76. No limit on n or on seams.

A is the component with all original polygon vertices. Other components
are B, C (square corners only among original vertices) and R (no tips).
All original H vertices collapse to 0. Full H-to-H pairs are omitted.
"""
from collections import Counter, defaultdict
from functools import lru_cache
from itertools import combinations, permutations, product

# Number the corners and flats by their incident component. A profile
# specifies the multisets of the four corner colors and of the flat colors.
W7 = (("BBCC", "AAABCRR", "R"),
      ("BBCC", "ABBBCRR", "R"),
      ("BBCC", "ABCRRRR", "R"))

W5 = (("BBBB", "ARRRR", "R"),
      ("BBBB", "ABBRR", "R"),
      ("BBBB", "AAARR", "R"),
      ("AABB", "BRRRR", "R"),
      ("AABB", "BBBRR", "R"),
      ("AABB", "AABRR", "R")) + tuple(
    ("BBCC", f, a) for f in ("AAABC", "ABBBC") for a in "ABC")


def cuts(word, k):
    """Every ordered decomposition into k nonempty words."""
    if not k:
        if not word:
            yield ()
        return
    for div in combinations(range(1, len(word)), k-1):
        yield tuple(word[a:b] for a, b in zip((0, *div), (*div, len(word))))


def orders(corners, flats):
    """No quotient by reflection or by permuting split polygon sides."""
    tips = sorted(set(permutations(corners)))
    for p in sorted(set(permutations(flats))):
        w = "".join(p)
        for s in range(2, len(w)+1):
            for count in (2, 4):
                for blocks in cuts(w[:s], count):
                    # If two sides are split, rotate so side 0 is split.
                    # For W=7 they are opposite since no corner is split.
                    placements = [blocks] if count == 4 else [
                        (blocks[0], "", blocks[1], "")]
                    if count == 2 and len(w) != 7:
                        placements.append((*blocks, "", ""))
                    for placement in placements:
                        for cs in tips:
                            square = tuple(cs[i] + v + cs[(i+1) % 4]
                                           for i, v in enumerate(placement))
                            for m in range(len(w)-s+1):
                                for extra in cuts(w[s:], m):
                                    yield square, tuple("A"+z+"A" for z in extra)


def intervals(square, polygon):
    """Each occurrence stores side number and both endpoint indices."""
    colors = ["A"]
    corners = set()
    groups = defaultdict(list)
    for i, side in enumerate(square + polygon):
        path = []
        for j, label in enumerate(side):
            if i >= 4 and j in (0, len(side)-1):
                path.append(0)
            elif i < 4 and j == len(side)-1:
                path.append(1 if i == 3 else len(colors))
            else:
                if i < 4 and j == 0:
                    corners.add(len(colors))
                path.append(len(colors))
                colors.append(label)
        for j, (a, b) in enumerate(zip(path, path[1:])):
            key = "".join(sorted(side[j:j+2]))
            if len(side) == 2:
                key += "!"  # full square sides must pair with one another
            groups[key].append((i, a, b))
    return colors, corners, groups


def pairings(items, colors, allow_whole):
    """Side -1 denotes a whole polygon side used in a cross."""
    if not items:
        yield ()
        return
    e, *rest = items
    i, a, b = e
    if allow_whole and i < 4:
        for tail in pairings(rest, colors, allow_whole):
            yield ((e, (-1, 0, 0)),) + tail
    for k, (j, c, d) in enumerate(rest):
        for tail in pairings(rest[:k]+rest[k+1:], colors, allow_whole):
            for x, y in ((c, d), (d, c)):
                if (colors[a], colors[b]) == (colors[x], colors[y]):
                    yield ((e, (j, x, y)),) + tail


@lru_cache(None)
def lengths(size, pairs):
    """Necessary length conditions, using signed sums of side equations."""
    for sign in product((-1, 0, 1), repeat=size):
        slope = sum(sign[:4])
        if slope > 0:
            continue
        value = 3*slope + sum(sign[4:]) - sum(sign[i] for i, j in pairs if j < 0)
        if value > 0:
            continue
        coeff = [sign[i] + sign[j] for i, j in pairs if j >= 0]
        if all(x >= 0 for x in coeff) and (slope < 0 or value < 0 or any(coeff)):
            return False
    return True


def links(pairs):
    # Fix the first cross as reference. The bit is the exponent mod 2
    # of the linear coefficient in mu_(4n), even for a reflection.
    cross = next((i % 2 for (i, a, b), (j, c, d) in pairs
                  if i < 4 and (j < 0 or j >= 4)), None)
    if cross is None:
        return []
    def bit(i):
        return i % 2 if 0 <= i < 4 else cross
    result = []
    for (i, a, b), (j, c, d) in pairs:
        value = bit(i) ^ bit(j)
        result.extend(((a, c, value), (b, d, value)))
    return result


def rims(edges, colors, corners, annulus):
    """Collapse H tips only; all circuits avoiding 0 are still exact."""
    groups = list(range(len(colors)))
    for x, y, _ in edges:
        a, b = groups[x], groups[y]
        groups = [a if v == b else v for v in groups]
    counts = Counter()
    parallel = not any(e[2] for e in edges)
    for component in set(groups):
        ids = {i for i, v in enumerate(groups) if v == component}
        color = colors[component]
        counts[color] += 1
        v = len(ids & corners)
        if v % 2:
            return False
        if 0 not in ids:
            half = (len(ids) - v + v//2) % 2
            if half and (color != annulus or parallel):
                return False
    for color in set(colors):
        if color == annulus == "A" and counts[color] == 1:
            continue  # both rims may meet an original H vertex
        if counts[color] != 1 + (color == annulus):
            return False
    return True


def parity(edges):
    """Return the character on the half-sum, or None if not tested."""
    if sum((x == 0) + (y == 0) for x, y, _ in edges) > 2:
        return None
    todo = edges.copy()
    signed = 0
    while todo:
        start, x, bit = todo.pop()
        signed += bit
        while x != start:
            k = next(j for j, (a, b, _) in enumerate(todo) if x in (a, b))
            a, b, bit = todo.pop(k)
            if a == x:
                signed += bit
                x = b
            else:
                signed -= bit
                x = a
    assert signed % 2 == 0
    return (signed//2) % 2


def scan(profile, stats):
    for square, polygon in orders(*profile[:2]):
        stats[0] += 1
        colors, corners, groups = intervals(square, polygon)
        if any(len(items) % 2 for key, items in groups.items() if key != "AA"):
            continue
        # Whole H sides left for pairing must be even in number.
        if (len(groups.get("AA", ())) + len(polygon)) % 2 == 0:
            continue
        stats[1] += 1
        choices = (pairings(items, colors, key == "AA")
                   for key, items in groups.items())
        for parts in product(*choices):
            pairs = sum(parts, ())
            edges = links(pairs)
            if not edges or not rims(edges, colors, corners, profile[2]):
                continue
            stats[2] += 1
            side_pairs = tuple(sorted((x[0], y[0]) for x, y in pairs))
            if not lengths(4+len(polygon), side_pairs):
                continue
            stats[3] += 1
            if parity(edges) == 1:
                continue
            stats[4] += 1
            yield square, polygon, pairs


def roots(profile, s):
    # Only these cases reach this step. In each, all corners are unsplit.
    if profile == ("BBBB", "AAARR", "R"):
        assert len(s[2]) == len(s[3]) == 2
        return False  # adjacent full sides
    assert profile in (("BBCC", "AAABC", "A"), ("BBCC", "ABBBC", "A"))
    assert len(s[1]) == len(s[3]) == 2
    a, b = s[0][1:-1], s[2][1:-1]
    if profile[1] == "AAABC":
        return "A" in a and "A" in b
    return ("A" in a and "B" in b) or ("B" in a and "A" in b)


def diameter(pairs):
    # On sides 0 and 2 the indices increase, without wraparound.
    for side in (0, 2):
        seq = sorted((min(a, b), j) for pair in pairs
                     for (i, a, b), (j, c, d) in (pair, pair[::-1]) if i == side)
        for rest in (seq[1:], seq[:-1]):
            others = {j for pos, j in rest}
            if (len(rest) == 1 and others == {-1}) or (
                    len(others) == 1 and min(others) >= 4):
                return False  # complement of this corner interval has length <= 1
    return True


def check_shape(s, h, pairs):
    assert not h
    shift = 0 if len(s[0]) == 4 else 5
    if shift:
        s = s[2:] + s[:2]
    assert s in (("CAAB", "BC", "CBACB", "BC"),
                 ("BAAC", "CB", "BCABC", "CB"))

    def index(a):
        return 1 + (a-1-shift) % 9 if a else 0

    def key(a, b, c, d):
        return tuple(sorted((tuple(sorted((a, c))), tuple(sorted((b, d))))))

    # One item per band, retaining its two endpoint correspondences.
    observed = Counter(key(index(a), index(b), index(c), index(d))
                       for (i, a, b), (j, c, d) in pairs)
    expected = Counter([key(1, 2, 8, 7), key(2, 3, 0, 0), key(3, 4, 7, 6),
                        key(4, 5, 9, 1), key(5, 6, 8, 9)])
    assert observed == expected


def run(profile):
    stats = [0]*7
    for s, h, pairs in scan(profile, stats):
        assert profile in W5
        if not roots(profile, s):
            continue
        stats[5] += 1
        if not diameter(pairs):
            continue
        stats[6] += 1
        check_shape(s, h, pairs)
    return tuple(stats)


EXPECTED = (
    (264600, 17600, 896, 96, 0, 0, 0),
    (264600, 12208, 272, 64, 0, 0, 0),
    (132300, 5840, 1096, 0, 0, 0, 0),
    (175, 47, 4, 4, 0, 0, 0),
    (1050, 262, 76, 8, 0, 0, 0),
    (350, 170, 28, 18, 6, 0, 0),
    (1050, 84, 44, 0, 0, 0, 0),
    (2100, 216, 0, 0, 0, 0, 0),
    (6300, 996, 48, 32, 0, 0, 0),
    (4200, 504, 640, 36, 36, 20, 4),
    (4200, 504, 24, 0, 0, 0, 0),
    (4200, 504, 24, 0, 0, 0, 0),
    (4200, 376, 252, 28, 28, 16, 0),
    (4200, 376, 104, 0, 0, 0, 0),
    (4200, 376, 0, 0, 0, 0, 0),
)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O")
    print("corners flats annulus | orders color rims length parity roots diameter")
    assert len(W7 + W5) == len(EXPECTED)
    for profile, target in zip(W7 + W5, EXPECTED):
        stats = run(profile)
        print(*profile, "|", *stats)
        assert stats == target
    # With L > 3, the bar in the final case has length > 5L/6.
    # Required radius ratio > 1/2 + (5/6)^2/8, but the actual ratio < 7/12.
    from fractions import Fraction as Q
    assert Q(157, 50) - 2*Q(22, 7)**3/(3*11**2) > Q(12, 7)**2
    assert Q(1, 2) + Q(5, 6)**2/8 > Q(7, 12)
    print("W=7 empty. W=5 one shape (4 labelings), excluded in ROUND-76 section 5.")
