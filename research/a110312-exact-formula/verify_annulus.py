"""Local checks for ROUND-03. Run next to verify_square.py with Python 3.10+.

No numerical search. Check the necessary conditions in §2, and the
rational bounds of §4. The simultaneous tracing argument is on paper.
"""

from fractions import Fraction as Q
from verify_square import words, pairings


def check(word, pairs):
    edges = tuple(zip(word, word[1:] + word[:1]))
    full = [a in "ABCD" and b in "ABCD" for a, b in edges]
    links = {a: [] for a in word}
    for i, j, rev in pairs:
        if full[i] != full[j]:
            return None
        other = edges[j][::-1] if rev else edges[j]
        for a, b in zip(edges[i], other):
            links[a].append(b)
            links[b].append(a)
    if any(sorted(links[c]) != [d, d] for c, d in ("RS", "SR")):
        return None
    for f in "FG":
        a, b = links[f]
        if a == b or a not in "ABCD" or b not in "ABCD" or b not in links[a]:
            return None
    # If one root has the whole side as its two incident intervals,
    # so does the other: the intervals are paired one-to-one.
    whole = [set(links_near(word, root)) <= set("ABCD") for root in "RS"]
    if whole[0] != whole[1]:
        return None
    if all(whole):
        assert word == "ARBFCSDG"
        assert all(b in links[a] for a, b in ("AD", "BC"))
        return "flat on each base"
    assert word in {"ARFBCSGD", "ARFBCGSD", "AFRBCSGD", "AFRBCGSD"}
    assert set(links["F"]) == set("CD") and set(links["G"]) == set("AB")
    return "flat on each root side"


def links_near(word, root):
    i = word.index(root)
    return word[i-1], word[(i+1) % len(word)]


def main():
    counts = {}
    patterns = tuple(pairings(tuple(range(8))))
    for word in words():
        for pairs in patterns:
            result = check(word, pairs)
            counts[result] = counts.get(result, 0) + 1
    assert counts == {None: 35273, "flat on each base": 3,
                      "flat on each root side": 4}
    r, u = Q(59, 100), Q(7, 100)
    assert Q(11, 32) > Q(29, 50)**2 and 5 * Q(29, 50) * r**2 > 1
    assert (1+u)**2 + Q(1, 4) - 4*r**2 == Q(1, 400)
    assert Q(1, 4) + (1-r-u)**2 - r**2 == Q(7, 400)
    print(counts)
    print("Rational margins verified: 1/400 and 7/400")


if __name__ == "__main__":
    main()
