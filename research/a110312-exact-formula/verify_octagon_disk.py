"""Disk cut at the common end of two complete adjacent sides, ROUND-15.

Run in the research directory. With --csv print the retained labels.
Only necessary conditions on exterior data are tested.
"""
from collections import Counter
import csv
from math import gcd
import sys

from verify_octagon_two_flats import (circuits, data, subgroup, turn,
                                      verify_half_sum)


def cases():
    """Replay the filters of ROUND-14, keeping the endpoint links."""
    for label, links, operators in data():
        cs = circuits(links)
        if not cs:
            continue
        disk, x, y = sorted(cs, key=turn)
        if turn(disk) or not turn(x) or turn(x) != turn(y):
            continue
        step = subgroup(operators)
        if not step or turn(x) % gcd(8, 2*step):
            continue
        if verify_half_sum(links, operators, step):
            yield label, links, disk, x, y, step


def walk(links, start):
    """List (vertex, outgoing link index) around a degree-two circuit."""
    used = set()
    u = start
    while True:
        k = next(i for i, e in enumerate(links) if u in e and i not in used)
        yield u, k
        used.add(k)
        a, b = links[k]
        u = b if a == u else a
        if u == start:
            return


def charge(u):
    return 3 if u < 8 else -2 if u < 12 else -4


def evaluate(label, links, disk):
    # For j=1 the complete sides are 2 and 3, meeting at square vertex 11.
    if label[0] != 1 or 11 not in disk:
        return "other", None
    path = tuple(walk(links, 11))
    assert sorted(u for u, _ in path) == list(disk)
    assert {path[0][1], path[-1][1]} == {2, 3}
    rest = [u for u, _ in path[1:]]
    assert sum(charge(u) for u, _ in path) % 8 == 0
    cuts = [i for i in range(1, len(rest))
            if sum(map(charge, rest[:i])) % 8 == 1
            and sum(map(charge, rest[i:])) % 8 == 1]
    if not cuts:
        assert list(map(charge, rest)) == [-2, -4, 3, 3, -4, -2]
        return "impossible", None
    assert list(map(charge, rest)) == [-2, 3, 3, -2] and cuts == [2]
    # Link at the cut separates the two octagon tips. Two consecutive
    # link indices belong to one interval pair, indexed from zero.
    link = path[cuts[0]][1]
    assert link >= 8 and set(links[link]) == set(rest[1:3])
    return "longer", link//2


def examine(as_csv):
    counts = Counter()
    if as_csv:
        out = csv.writer(sys.stdout, lineterminator="\n")
        out.writerow("j f g r s k rev pair1 pair2 pair3 step disk rim1 rim2 longer".split())
    for label, links, disk, x, y, step in cases():
        kind, band = evaluate(label, links, disk)
        counts[kind] += 1
        if as_csv and kind != "impossible":
            out.writerow((*label, step, *("-".join(map(str, vs)) for vs in (disk, x, y)),
                          "" if band is None else f"pair{band-3}"))
    assert counts == {"impossible": 6, "longer": 20, "other": 220}
    if not as_csv:
        print("Input:", sum(counts.values()))
        print("Excluded by the ordered cut:", counts["impossible"])
        print("Strict itinerary inequalities:", counts["longer"])
        print("Retained:", counts["longer"] + counts["other"])


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O")
    examine("--csv" in sys.argv)
