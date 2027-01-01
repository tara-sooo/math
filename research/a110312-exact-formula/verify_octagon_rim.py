"""Select an annulus rim and check the finite cases of ROUND-16 (W=2).

The itinerary lengths are unknown. A CSV row gives the coefficients of
their necessary lower bound, not a realized itinerary or a dissection.
"""
from collections import Counter
import csv
from itertools import product
import sys

from verify_octagon_disk import cases, evaluate, walk


BANDS = ("b", "L", "cross0", "crossj", "pair1", "pair2", "pair3")
EXPECTED = {"L": 108, "b": 14, "Lb": 56, "LLb": 42,
            "HH": 15, "HHHH-opposite": 4, "HHHH-equal": 1}


def select(x, y):
    # Prefer a rim consisting of square corners. Otherwise use a pure
    # octagon rim. Neither a flat nor a cross belongs to the chosen rim.
    square = [r for r in (x, y) if all(8 <= u < 12 for u in r)]
    if square:
        chosen, = square
    else:
        chosen, = [r for r in (x, y) if all(u < 8 for u in r)]
    return chosen


def signs(label):
    return (2*label[3]-1, 2*label[4]-1, 1, 1-2*label[6],
            *(2*int(p[-1])-1 for p in label[7:]))


def inspect(label, links, rim):
    det = signs(label)
    eps, count, signed = {}, [0]*7, [0]*7
    s = 1
    for u, i in walk(links, min(rim)):
        assert u not in eps
        eps[u] = s
        a, b = links[i]
        band = i//2
        count[band] += 1
        signed[band] += 1 if u == a else -1
        s *= det[band]
    assert s == 1 and set(eps) == set(rim)
    assert count[2:4] == [0, 0]
    # Check both exterior intervals in every band.
    jumps, parity = [], [0]*3  # b, L, h
    for band, d in enumerate(det):
        (p, q), (r, t) = links[2*band:2*band+2]
        a, b, c, e = [eps.get(v, 0) for v in (p, q, r, t)]
        assert b == d*a and e == d*c
        assert int(bool(a)) + int(bool(c)) == count[band]
        if count[band]:
            jumps.append(abs(a-c))
        else:
            parity[min(2, band)] ^= int(d < 0)
    # A single-level boundary forces the parity triple to be constant.
    if count[0:2] == [0, 1]:
        assert parity[1] == 0 and any(parity)
        kind = "L"
    elif count[0:2] == [1, 0]:
        assert parity[0] == 0 and parity[1] == 1
        kind = "b"
    elif count[0:2] == [1, 1]:
        assert det[:2] == (-1, -1) and set(eps.values()) == {-1, 1}
        for u in rim:
            assert sorted(i//2 for i, link in enumerate(links) if u in link) == [0, 1]
        kind = "Lb"
    elif count[0:2] == [1, 2]:
        assert jumps == [1, 2]
        kind = "LLb"
    elif len(rim) == 2:
        assert len(set(parity)) == 2
        kind = "HH"
    else:
        assert len(rim) == 4 and sorted(count[4:]) == [1, 1, 2]
        if 2 in jumps:
            kind = "HHHH-opposite"
        else:
            assert label == (1, 0, 1, 0, 0, 4, 0, "1-3-1", "2-6-1", "5-7-1")
            k = count.index(2)
            assert signed[k] == 0 and all(det[j] == 1 for j in (4, 5, 6))
            assert len(set(eps.values())) == 1
            kind = "HHHH-equal"
    if kind in ("L", "b", "Lb", "HH"):
        assert jumps == [1]*len(rim)
    elif kind == "HHHH-equal":
        assert sorted(jumps) == [0, 1, 1]
    else:
        assert sorted(jumps) == sorted(v for v in count if v)
    return kind, count, parity


def short_words():
    """Independent finite check of the cyclic word bounds in section 4."""
    for n in (2, 4, 6, 8):
        for w in product(range(4), repeat=n):
            if sorted(w[::2]) != sorted(w[1::2]):
                continue
            if any(w[i] == w[i-1] for i in range(n)):
                continue
            assert n in (6, 8) and max(Counter(w).values()) == 2
            if n == 6:
                assert w[:3] == w[3:]


def examine(as_csv):
    short_words()
    totals, rows = Counter(), Counter()
    if as_csv:
        out = csv.writer(sys.stdout, lineterminator="\n")
        out.writerow("j f g r s k rev pair1 pair2 pair3 kind rim".split()
                     + ["m_"+name for name in BANDS] + ["p_b", "p_L", "p_h"])
    for label, links, disk, x, y, step in cases():
        if evaluate(label, links, disk)[0] == "impossible":
            continue
        rim = select(x, y)
        kind, count, parity = inspect(label, links, rim)
        totals[kind] += 1
        if kind in ("L", "b", "HH"):
            rows[kind, tuple(parity)] += 1
        if as_csv:
            out.writerow((*label, kind, "-".join(map(str, rim)), *count, *parity))
    assert totals == EXPECTED
    assert rows == {("L", (1, 0, 1)): 36, ("L", (1, 0, 0)): 52,
                    ("L", (0, 0, 1)): 20, ("b", (0, 1, 0)): 8,
                    ("b", (0, 1, 1)): 6, ("HH", (1, 1, 0)): 3,
                    ("HH", (0, 1, 1)): 12}
    if not as_csv:
        for key in EXPECTED:
            print(key, totals[key])
        print("Total:", sum(totals.values()))


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O")
    examine("--csv" in sys.argv)
