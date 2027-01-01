"""Finite data used by ROUND-17. Run with or without --csv."""
from collections import Counter
import csv
from itertools import product
import sys

from verify_octagon_disk import cases, evaluate, walk
from verify_octagon_rim import EXPECTED, inspect, select, signs
from verify_octagon_two_flats import action


def check_small_returns():
    # With all signed counts even, a short open return that changes
    # owners at each seam has only one possible pattern up to renaming.
    for n in (2, 4):
        for w in product(range(4), repeat=n):
            if any(x == y for x, y in zip(w, w[1:])):
                continue
            if any(count % 2 for count in Counter(w).values()):
                continue
            assert n == 4 and w[:2] == w[2:]


def second_rim(label, links, other):
    # For a mixed rim, align the sign of one of its crosses to +1.
    # This changes both cross signs together, even for an inactive cross.
    ids = [i//2 for _, i in walk(links, min(other))]
    det = list(signs(label))
    crosses = [k for k in (2, 3) if k in ids]
    if crosses and det[crosses[0]] < 0:
        det[2], det[3] = -det[2], -det[3]
    one_sign = all(det[k] == 1 for k in ids)
    p = [0]*3
    for i in range(7):
        if i not in ids:
            p[min(i, 2)] ^= int(det[i] < 0)
    if one_sign:
        assert len(set(p)) > 1
    two = len(other) == 2
    if two:
        assert len(set(ids)) == 2 and min(ids) >= 4
        assert len(set(p)) > 1
        # The two links have different octagon pairs, each used once.
        assert all(u < 8 for u in other)
    return one_sign, two


def bounds():
    for label, links, disk, x, y, step in cases():
        if evaluate(label, links, disk)[0] == "impossible":
            continue
        rim = select(x, y)
        kind, m, parity = inspect(label, links, rim)
        paired = second_rim(label, links, y if x == rim else x)
        det = signs(label)
        signed = [0]*7
        for u, i in walk(links, min(rim)):
            signed[i//2] += 1 if u == links[i][0] else -1
        one_sign = all(det[i] == 1 for i in range(7) if m[i])
        if one_sign:
            assert len(set(parity)) > 1
        bound = 10
        if kind in ("LLb", "HHHH-opposite"):
            bound = 12
        if kind == "LLb":
            j, f, g, r, s = label[:5]
            assert j == 1 and abs(signed[0]) == 1 and abs(signed[1]) == 2
            assert action(0, 2*j, r) == (1, 6)
            assert action(4, 6, s)[0] == -1
        if kind == "HHHH-equal":
            assert m[4:] == [1, 2, 1] and signed[5] == 0
            ops = [action(*map(int, v.split("-"))) for v in label[7:]]
            assert ops == [(1, 6), (1, 0), (1, 6)]
            bound = 14
        if paired[1]:
            assert kind == "LLb"
        yield label, kind, one_sign, bound, paired


def examine(as_csv):
    check_small_returns()
    kinds, counts, signs_by_kind = Counter(), Counter(), Counter()
    same_other = two_other = 0
    if as_csv:
        out = csv.writer(sys.stdout, lineterminator="\n")
        out.writerow("j f g r s k rev pair1 pair2 pair3 kind one_sign M_min other_one_sign other_two_H".split())
    for label, kind, one_sign, bound, paired in bounds():
        same_other += paired[0]
        two_other += paired[1]
        kinds[kind] += 1
        counts[bound] += 1
        if one_sign:
            signs_by_kind[kind] += 1
        if as_csv:
            out.writerow((*label, kind, int(one_sign), bound, *map(int, paired)))
    assert kinds == EXPECTED
    assert (same_other, two_other) == (14, 28)
    assert counts == {10: 193, 12: 46, 14: 1}
    assert signs_by_kind == {"L": 108, "b": 14, "HH": 5, "HHHH-equal": 1}
    if not as_csv:
        print("Input:", sum(kinds.values()))
        print("One sign on the chosen rim:", dict(signs_by_kind))
        print("Lower bounds on M:", dict(sorted(counts.items())))
        print("Other rim, one sign after alignment:", same_other)
        print("Other rim, two octagon links:", two_other)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O")
    examine("--csv" in sys.argv)
