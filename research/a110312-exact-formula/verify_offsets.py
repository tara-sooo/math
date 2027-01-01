"""Check the twelve W=0 patterns, ROUND-06 and ROUND-10. Python 3.10+."""

from itertools import product
from verify_square import pairings
from verify_circuits import components, edges

WORD = "ABCD"
CORNERS = dict(zip(WORD, [(0, 0), (1, 0), (1, 1), (0, 1)]))


def linear(i, j, reverse, vec):
    # Directed sides have argument i*pi/2. Same endpoint order gives
    # z -> i^(i+j) * conjugate(z); reversed order gives i^(j-i+2) * z
    # where i in the powers denotes the imaginary unit.
    x, y = vec
    turns = j - i + 2 if reverse else i + j
    if not reverse:
        y = -y
    for _ in range(turns % 4):
        x, y = -y, x
    return x, y


def admissible(pairs, group=WORD):
    es = edges(WORD)
    for base in product((-1, 0, 1), repeat=2):
        signs = {min(group): base}
        valid = True
        for _ in WORD:
            for i, j, rev in pairs:
                for a, b in zip(es[i], es[j][::-1] if rev else es[j]):
                    for x, y, k, l in [(a, b, i, j), (b, a, j, i)]:
                        if x in signs:
                            image = linear(k, l, rev, signs[x])
                            if signs.setdefault(y, image) != image:
                                valid = False
        assert set(signs) == set(group)
        # The matrices are signed permutations, so coordinate signs are
        # propagated exactly. Only the inward weak inequalities are used.
        if valid and all(s * (1 - 2*c) >= 0 for u in group
                         for s, c in zip(signs[u], CORNERS[u])):
            yield base


if __name__ == "__main__":
    from collections import Counter

    checked = Counter()
    for pairs in pairings(tuple(range(4))):
        groups = components(WORD, pairs)
        for group in groups:
            assert list(admissible(pairs, group)) == [(0, 0)]
        checked[tuple(sorted(map(len, groups)))] += 1
    assert checked == {(4,): 5, (1, 3): 4, (2, 2): 1, (1, 1, 2): 2}
    print("patterns by circuit sizes:", dict(sorted(checked.items())))
    print("only zero displacement on every circuit")
