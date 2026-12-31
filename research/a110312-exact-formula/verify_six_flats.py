"""Small independent tests for ROUND-04. Python 3.10+, standard library."""

from collections import Counter
from fractions import Fraction as Q
from itertools import combinations, permutations, product
from verify_square import pairings


def bounds():
    r, h = Q(7, 12), Q(13, 36)
    # sin(pi/5) > 1/(5 r^2), since its square is (5-sqrt(5))/8
    m = 5 - 8 / (5*r*r)**2
    assert m > 0 and m*m > 5
    # 2 r sin(pi/10) < h, since sin(pi/10) = (sqrt(5)-1)/4
    assert (1 + 2*h/r)**2 > 5
    assert (1-h)**2 + 1 > 4*r*r
    assert (1-h/2)**2 - 4*(2*r-1) == Q(25, 5184)


def placements():
    # Start at A, insert X,Y,T,F into the 4 open sides. X before Y by symmetry.
    for c in combinations(range(1, 8), 3):
        for flat in permutations("XYTF"):
            if flat.index("Y") < flat.index("X"):
                continue
            v, f = iter("ABCD"), iter(flat)
            yield "".join(next(v) if i == 0 or i in c else next(f) for i in range(8))


def check_case(word, stats):
    # ROUND-04, section 4.2. Give each cross a distinct square corner.
    tips, roots = set("ABCD"), set("XYT")
    e = list(zip(word, word[1:] + word[:1]))
    whole = [set(edge) <= tips for edge in e]
    if sum(whole) % 2:
        return
    sides = {}
    for i, start in enumerate("ABCD"):
        left, right = word.index(start), word.index("BCDA"[i]) or 8
        sides[start] = set(word[left+1:right])
    unrooted = {i for i, a in enumerate("ABCD") if not sides[a] & roots}
    if any((i+1) % 4 in unrooted for i in unrooted):
        return
    choices = [[i for i, edge in enumerate(e) if c in edge and tips & set(edge)]
               for c in "XY"]
    for i, j in product(*choices):
        u, v = next(iter(tips & set(e[i]))), next(iter(tips & set(e[j])))
        if u == v:
            continue
        a, b = sorted(tips - {u, v})
        need = Counter(tuple(sorted(pair)) for pair in
                       [("X", "Y"), (u, v), ("T", "T"), ("F", a), ("F", b), (a, b)])
        free = tuple(k for k in range(8) if k not in (i, j))
        for pairs in pairings(free):
            if any(whole[x] != whole[y] for x, y, _ in pairs):
                continue
            seen = Counter(tuple(sorted(pair)) for x, y, rev in pairs
                           for pair in zip(e[x], e[y][::-1] if rev else e[y]))
            if need != seen:
                continue
            stats["combinatorial"] += 1
            # If X (or Y) is the only root on that side and the next
            # whole root-free side meets its far end, the exposed arc
            # has squared diameter at least 1 + (1-h)^2.
            def too_long(k, root):
                first, last = e[k]
                near = last if first == root else first
                direction = -1 if first == root else 1
                near_index = "ABCD".index(near)
                side = (near_index - (direction == -1)) % 4
                return (sides["ABCD"[side]] & roots == {root}
                        and (side+direction) % 4 in unrooted)
            if not (too_long(i, "X") or too_long(j, "Y")):
                stats["residual"] += 1


if __name__ == "__main__":
    bounds()
    words = set(placements())
    assert len(words) == 420
    stats = Counter()
    for word in words:
        check_case(word, stats)
    print("Exact bounds passed. Square words:", len(words), dict(stats))
    assert stats["combinatorial"] == 12 and not stats["residual"]
