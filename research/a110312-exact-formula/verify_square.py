"""Enumerate the necessary square endpoint data in ROUND-02, §3.

No solver or floating point. The only length test here is that a full
side cannot pair with a proper part of a side. The geometry is in the note.
Run with python3 verify_square.py (Python 3.10+).
"""

from itertools import combinations_with_replacement


def words():
    # Two additional flat points F, G, labelled in traversal order.
    # The corners are ABCD. R and S lie on the open sides AB and CD.
    for i, j in combinations_with_replacement(range(6), 2):
        yield "".join(c + ("F" if t == i else "") + ("G" if t == j else "")
                      for t, c in enumerate("ARBCSD"))


def pairings(indices):
    if not indices:
        yield ()
        return
    i = indices[0]
    for t in range(1, len(indices)):
        for suffix in pairings(indices[1:t] + indices[t+1:]):
            for reverse in (False, True):
                yield ((i, indices[t], reverse),) + suffix


def test(word, pairs):
    intervals = tuple(zip(word, word[1:] + word[:1]))
    full = [a in "ABCD" and b in "ABCD" for a, b in intervals]
    if any(full[i] != full[j] for i, j, _ in pairs):
        return False
    # Pair the two interval flags. All endpoint vertices have degree 2,
    # including loops and parallel edges, so components are circuits.
    components = {c: {c} for c in word}
    for i, j, rev in pairs:
        other = intervals[j][::-1] if rev else intervals[j]
        for a, b in zip(intervals[i], other):
            merged = components[a] | components[b]
            for c in merged:
                components[c] = merged
    if any(components[c] != {c} for c in "RS"):
        return False
    return all(len(components[c]) == 3 and len(components[c] & set("FG")) == 1
               for c in "ABCDFG")


def main():
    inputs = tuple(words())
    patterns = tuple(pairings(tuple(range(8))))
    assert len(inputs) == len(set(inputs)) == 21
    assert len(patterns) == len(set(patterns)) == 105 * 16
    survivors = {(word, pairs) for word in inputs for pairs in patterns
                 if test(word, pairs)}
    assert survivors == {
        ("ARFBCGSD", ((0, 1, True), (2, 4, False),
                      (3, 7, False), (5, 6, True))),
        ("AFRBCSGD", ((0, 6, False), (1, 2, True),
                      (3, 7, False), (4, 5, True))),
    }
    print(len(inputs) * len(patterns), "labelled patterns checked")
    for w, pairs in sorted(survivors):
        print(w, pairs)
    print(len(survivors), "survive these necessary conditions")


if __name__ == "__main__":
    main()
