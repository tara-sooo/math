"""Enumerate normalized exterior data for W=2, square and octagon.

All parent boundaries run counterclockwise. Edges and vertices 0..7
are the octagon. The square corners are 8..11 and flats are 12,13.
Run with --csv to print the surviving labeled assignments.
The directed square pieces (sides or subintervals) are stored by endpoints.
"""
import csv
import sys
from collections import Counter
from itertools import product
from math import gcd
from verify_square import pairings


def oct_edge(i):
    return i, (i+1) % 8


def square(j, f, g):
    cross, rest, full = [], [], []
    for i in range(4):
        a, b = 8+i, 8+(i+1) % 4
        if i in (0, j):
            mid = 12 + int(i == j)
            bit = f if i == 0 else g
            subs = [(a, mid), (mid, b)]
            cross.append(subs[bit])
            rest.append(subs[1-bit])
        else:
            full.append((a, b))
    return cross, rest, full


def links(e, f, reverse):
    return list(zip(e, f[::-1] if reverse else f))


def circuits(pairs):
    c = list(range(14))
    for a, b in pairs:
        k, l = c[a], c[b]
        if k != l:
            c = [l if v == k else v for v in c]
    if len(set(c)) == 3:
        return [tuple(i for i, v in enumerate(c) if v == k)
                for k in sorted(set(c))]
    return []


def profile(vs):
    return (sum(v < 8 for v in vs), sum(8 <= v < 12 for v in vs),
            sum(v >= 12 for v in vs))


def turn(vs):
    t, v, w = profile(vs)
    a = (3*t-2*v-4*w) % 8
    return min(a, 8-a)


def subgroup(ops):
    """Positive step in Z/8 of the rotations, or zero if no reflection."""
    angles = [b for d, b in ops if d == 1]
    axes = [b for d, b in ops if d == -1]
    if not axes:
        return 0
    return gcd(8, *angles, *(b-axes[0] for b in axes))


def action(a, b, reverse, cross=False):
    """Map angle z to d*z+offset. All units are pi/4."""
    d = 1 if reverse else -1
    if cross:
        d = -d
    return d, (b+4*reverse-d*a) % 8


def data():
    # Align the first cross with the octagon edge (0,1), in this order.
    # Emit two consecutive links per band, with one common direction.
    for j, f, g, r, s in product((1, 2), (0, 1), (0, 1), (0, 1), (0, 1)):
        cross, rest, full = square(j, f, g)
        u, v = [i for i in range(4) if i not in (0, j)]
        pre = (links(*rest, r) + links(*full, s)
               + links(cross[0], oct_edge(0), False))
        mats = [action(0, 2*j, r), action(2*u, 2*v, s), (1, 0)]
        for k, rev in product(range(1, 8), (0, 1)):
            base = pre + links(cross[1], oct_edge(k), rev)
            ops = mats + [action(2*j, k, rev, cross=True)]
            for ps in pairings(tuple(i for i in range(1, 8) if i != k)):
                pairs = base.copy()
                operators = ops.copy()
                for a, b, bit in ps:
                    pairs += links(oct_edge(a), oct_edge(b), bit)
                    operators.append(action(a, b, bit))
                label = (j, f, g, r, s, k, rev) + tuple(
                    f"{a}-{b}-{int(bit)}" for a, b, bit in ps)
                yield label, pairs, operators


def verify_half_sum(pairs, ops, step):
    # Trace the *oriented* circuit walks. Loops start and finish at
    # the same vertex, and two parallel links keep their own indices.
    walks = []
    used = set()
    for i, (a, b) in enumerate(pairs):
        if i in used:
            continue
        walk = [(i, 1)]
        used.add(i)
        while b != a:
            k, = [j for j, edge in enumerate(pairs) if b in edge and j not in used]
            u, v = pairs[k]
            walk.append((k, 1 if b == u else -1))
            used.add(k)
            b = v if b == u else u
        walks.append(walk)
        # Independently check the signed-angle formula by composing maps.
        sign, offset = 1, 0
        for k, sense in walk:
            d, m = ops[k//2]
            sign = d*sign
            offset = (d*offset + (m if sense == 1 else -d*m)) % 8
        assert sign == 1
        vs = [pairs[k][0 if sense == 1 else 1] for k, sense in walk]
        assert min(offset, 8-offset) == turn(vs)
    assert len(walks) == 3 and len(used) == 14

    ref = next(m for d, m in ops if d == -1)
    results = set()
    for signs in product((-1, 1), repeat=3):
        coeffs = [0]*len(ops)
        for choice, walk in zip(signs, walks):
            for k, sense in walk:
                coeffs[k//2] += choice*sense
        det = par = 0
        for twice, (d, m) in zip(coeffs, ops):
            value = m - (ref if d == -1 else 0)
            assert value % step == 0 and twice % 2 == 0
            det += (twice//2)*(d == -1)
            par += (twice//2)*(value//step)
        results.add((det % 2, par % 2))
    result, = results
    return result == (0, 0)


def examine(as_csv):
    counts, profiles, local, by_step = Counter(), Counter(), Counter(), Counter()
    if as_csv:
        out = csv.writer(sys.stdout, lineterminator="\n")
        out.writerow("j f g r s k rev pair1 pair2 pair3 step disk rim1 rim2".split())
    for label, pairs, matrices in data():
        counts["total"] += 1
        cs = circuits(pairs)
        if not cs:
            continue
        counts["three"] += 1
        d, x, y = sorted(cs, key=turn)
        if turn(d) or turn(x) != turn(y) or not turn(x):
            continue
        counts["rotations"] += 1
        step = subgroup(matrices)
        if not step or turn(x) % gcd(8, 2*step):
            continue
        counts["core"] += 1
        passed = verify_half_sum(pairs, matrices, step)
        by_step[step, passed] += 1
        if not passed:
            continue
        counts["half"] += 1
        profiles[profile(d), tuple(sorted((profile(x), profile(y))))] += 1
        local[label[:5]] += 1
        if as_csv:
            out.writerow((*label, step, *("-".join(map(str, vs)) for vs in (d, x, y))))

    assert counts == dict(total=53760, three=15210, rotations=1056, core=536, half=246)
    assert by_step == {(1, True): 234, (1, False): 272, (2, True): 12, (2, False): 18}
    assert len(profiles) == 17 and len(local) == 16
    assert sum(n for key, n in local.items() if key[0] == 2) == 68
    if not as_csv:
        print(dict(counts))
        print("Step and half-sum result:", dict(sorted(by_step.items())))
        for shape, n in sorted(profiles.items()):
            print(shape, n)
        print("Local square data:", sorted(local.items()))


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O")
    examine("--csv" in sys.argv)
