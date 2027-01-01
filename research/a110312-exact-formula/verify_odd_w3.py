"""Check the exterior alternatives of ROUND-74 with integer arithmetic.

All original H vertices are represented by the same symbol *. This joins
their rims provisionally, never different complementary components.
Only necessary conditions are used. No bound on material edges is used.
"""
from collections import Counter
from itertools import product
from fractions import Fraction


def shapes():
    # Split sides 0 and j. x is a cross. b, r, s are paired segments.
    for j in (1, 2):
        for name in ("halves", "whole"):
            for left, right in product(("xb", "bx"), repeat=2):
                yield name, j, left, right
        for left in ("xrr", "rxr", "rrx"):
            yield "double", j, left, "ss"
        for left, right in product(("brr", "rbr", "rrb"), ("xb", "bx")):
            yield "single", j, left, right


def graphs():
    # Uppercase square corners, lowercase square flats, H midpoint F.
    for name, j, left, right in shapes():
        words = {0: left, j: right}
        sides = [words.get(i, "L") for i in range(4)]
        intervals = {}
        for i, word in enumerate(sides):
            flats = ("ef" if i == 0 else "g")[:len(word)-1]
            path = "ABCD"[i] + flats + "BCDA"[i]
            for k, symbol in enumerate(word):
                intervals.setdefault(symbol, []).append(path[k:k+2])
        cross = intervals.pop("x")
        # H halves either both cross to S, or pair to each other.
        options = {"halves": list(product(("*F", "F*"), repeat=2)),
                   "whole": [("**", "**", "loop"), ("**", "**", "joined")]}
        for targets in options.get(name, [("**",)]):
            for bits in product((0, 1), repeat=len(intervals)):
                rev = dict(zip(intervals, bits))
                links = []
                for key, (a, b) in intervals.items():
                    links.extend(zip(a, b[::-1] if rev[key] else b))
                for x, y in zip(cross, targets):
                    links.extend(zip(x, y))
                if name == "whole":
                    links.extend([("F", "F")] if targets[-1] == "loop"
                                 else [("F", "*"), ("F", "*")])
                groups = {"*": {"*"}}
                for u, v in links:
                    merged = groups.get(u, {u}) | groups.get(v, {v})
                    for w in merged:
                        groups[w] = merged
                hub = groups["*"]
                others = sorted({frozenset(g) for g in groups.values() if "*" not in g},
                                key=sorted)
                assert len(groups) == 8
                label = (name, j, left, right, targets, tuple(sorted(rev.items())))
                yield label, hub, others


def corners(g):
    return len(g & set("ABCD"))


def allocations(hub, others):
    # Specify the disk; everything else is the sole annulus.
    if len(others) == 1:
        yield others[0]  # the hub joins two rims
    if len(others) == 2:
        yield from (hub, *others)


def compatible(label, hub, others, disk):
    name, j, left, right, _, _ = label
    if "*" not in disk and not corners(disk):
        return False
    if any(corners(g) % 2 for g in [hub, *others]):
        return False
    if j == 1 and name == "double":
        # Reversed full sides isolate one corner. The other order is
        # ruled out by the parity of the half-sum of all three rims.
        return False
    if j == 2:
        # All visible multipliers are in mu_(2n).
        if any((len(g) - corners(g) + corners(g)//2) % 2 for g in others):
            return False
    if "*" in disk:
        v = corners(hub)
        w = len(hub) - 1 - v
    else:
        v = 4 - corners(disk)
        w = 3 - (len(disk) - corners(disk))
    if (w - (1 + v//2)) % 2:
        return False
    if "*" not in disk:
        q2 = len(disk) - corners(disk)//2 - 2
        if q2 < 0 or q2 % 2:
            return False
        if j == 2:
            # At each corner a full side meets one split side. An arm b
            # of length >= L-1 forces a split corner, hence one q unit.
            forced = 0
            for word, a, b in ((left, "A", "B"), (right, "C", "D")):
                forced += int(a in disk and word[0] == "b")
                forced += int(b in disk and word[-1] == "b")
            if 2*forced > q2:
                return False
        if q2 == 0 and j == 2:
            # No true S root in the disk. A rootless arc that includes
            # both ends of a split side also includes both full sides.
            for word, path in ((left, "A" + "ef"[:len(left)-1] + "B"),
                               (right, "C" + "g"[:len(right)-1] + "D")):
                if set(path) <= disk:
                    return False
    return True


def main():
    assert Fraction(11**2, 4) / Fraction(22, 7) - Fraction(22, 56) > 9
    assert 1 + Fraction(4, 9) > 4 * Fraction(59, 100)**2
    counts, kept = Counter(), []
    for label, hub, others in graphs():
        counts[label[0]] += 1
        for disk in allocations(hub, others):
            if compatible(label, hub, others, disk):
                kept.append((label, "".join(sorted(disk))))
    assert counts == {"double": 48, "halves": 128, "whole": 64, "single": 96}
    bits = (("L", 0), ("b", 1))
    assert kept == [
        (("halves", 2, "xb", "xb", ("F*", "F*"), bits), "ACF"),
        (("halves", 2, "bx", "bx", ("*F", "*F"), bits), "BDF"),
    ]
    print(dict(sorted(counts.items())))
    for row in kept:
        print(row)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O")
    main()
