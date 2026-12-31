"""Local circuit checks in ROUND-05. Use with Python 3.10+.

The full proof of the parity rule and of the classification is in the
note. Here we use only the square, without enumerating n-gon matchings.
"""

from collections import Counter
from itertools import combinations, product
from verify_square import pairings

CORNERS = set("ABCD")


def edges(word):
    return tuple(zip(word, word[1:] + word[:1]))


def links(word, pairs):
    e = edges(word)
    return [tuple(sorted(link)) for i, j, reverse in pairs
            for link in zip(e[i], e[j][::-1] if reverse else e[j])]


def components(word, pairs):
    cl = {a: {a} for a in word}
    for a, b in links(word, pairs):
        group = cl[a] | cl[b]
        for x in group:
            cl[x] = group
    return {frozenset(g) for g in cl.values()}


def full_sides(word):
    return tuple(i for i, edge in enumerate(edges(word)) if set(edge) <= CORNERS)


def two_flats():
    # Up to a square isometry. Choose the two short crossing intervals,
    # then pair the two full sides and the two remaining proper intervals.
    stats = Counter()
    for word in ("AXBCYD", "AXBYCD"):
        e = edges(word)
        full = full_sides(word)
        opts = [[i for i, edge in enumerate(e) if c in edge] for c in "XY"]
        for i, j, rf, rp in product(*opts, range(2), range(2)):
            stats["tested"] += 1
            proper = sorted(set(range(6)) - {i, j} - set(full))
            pairs = [(*full, rf), (*proper, rp)]
            ends = set(e[i] + e[j])
            closed = [c for c in components(word, pairs) if not c & ends]
            if not closed or any(len(c & CORNERS) % 2 for c in closed):
                continue
            stats["after parity"] += 1
            assert word == "AXBCYD" and len(closed) == 1
            assert len(closed[0]) == 2 and closed[0] <= CORNERS
            # This is a two-corner circuit on parallel split sides.
            # v/2+w' = 1 violates the second parity rule.
    assert stats == {"tested": 32, "after parity": 2}
    print("W=2:", dict(stats), "final 0")


def four_flats_mixed():
    # Section 4.2(3). Fix AX as the unique cross by a square isometry.
    # The square path of the mixed disk is X--V--A. The other disk
    # has F and the two remaining corners. T is an annulus singleton.
    passed = set()
    for i, j in combinations(range(2, 7), 2):
        for f, t in ("FT", "TF"):
            w = iter("BCD")
            word = "AX" + "".join(f if k == i else t if k == j else next(w)
                                  for k in range(2, 7))
            full = full_sides(word)
            if len(full) != 2:
                continue
            for v in "BCD":
                y, z = sorted(CORNERS - {"A", v})
                need = Counter(tuple(sorted(pair)) for pair in
                               ("X"+v, "A"+v, y+z, "F"+y, "F"+z, "TT"))
                for pairs in pairings(tuple(range(1, 7))):
                    if any((a in full) != (b in full) for a, b, _ in pairs):
                        continue
                    if need == Counter(links(word, pairs)):
                        passed.add((word, v, pairs))
                        # T alone has v/2+w' = 1.
                        assert {edges(word)[k] for k in full} == {("B","C"), ("D","A")}
    assert len(passed) == 2
    print("W=4, section 4.2(3):", sorted(w for w, _, _ in passed), "final 0")


def whole_sides():
    single = [p for p in pairings(tuple(range(4)))
              if len(components("ABCD", p)) == 1]
    reflecting = [p for p in single if any(not rev for _, _, rev in p)]
    assert len(single) == 5 and len(reflecting) == 4
    for pairs in reflecting:
        # Angles below are in quarter-turn units. For reversed endpoint
        # order the linear map is a rotation; otherwise a reflection.
        rotations = {(j-i+2) % 4 for i, j, rev in pairs if rev}
        axes = {(i+j) % 4 for i, j, rev in pairs if not rev}
        assert rotations <= {0} and len(axes) == 1
    print("W=0:", len(single), "one-circuit patterns,",
          len(reflecting), "with a reflection")


if __name__ == "__main__":
    two_flats()
    four_flats_mixed()
    whole_sides()
