"""Enumerate a T-independent dyadic necessary condition for W=2.

Only the seven exterior return signatures are used. The 136 records are
not excluded; their phase has the stronger ramification and degree constraints
in the accompanying proof. Run without flags, or --csv for all 240 rows.
"""
import argparse
from collections import Counter
import csv
from functools import reduce
from operator import xor
import sys

from verify_octagon_disk import cases, evaluate
from verify_octagon_pairings import matrices
from verify_octagon_rim import inspect, select


def entries():
    index = 0
    for label, links, disk, x, y, step in cases():
        if evaluate(label, links, disk)[0] == "impossible":
            continue
        index += 1
        kind = inspect(label, links, select(x, y))[0]
        ops = matrices(label)
        axes = [b for delta, b in ops if delta < 0]
        ds = set()
        for axis in axes:
            chi = []
            for delta, b in ops:
                delta_bit = int(delta < 0)
                shift = b - delta_bit*axis
                assert shift % step == 0
                chi.append(2*delta_bit + (shift//step) % 2)
            assert chi[2] == 0
            # The only exterior odd-length returns in the edge-count sense
            # are the two crosses (2,3); normalized p_3 is m_3 + m_2.
            ds.add(chi[0] ^ reduce(xor, chi[3:]))
        # Changing the reference reflection can shear the two coordinates,
        # but cannot change zero versus nonzero.
        assert len({d != 0 for d in ds}) == 1
        axis = axes[0]
        code = lambda op: (2*(op[0] < 0)
                    + ((op[1] - (axis if op[0] < 0 else 0))//step) % 2)
        digits = list(map(code, ops))
        b = digits[0]
        h = reduce(xor, digits[3:])
        yield index, label, kind, b, h, b ^ h


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--csv", action="store_true")
    args = parser.parse_args()
    rows = list(entries())
    hist = Counter(r[-1] for r in rows)
    finer = Counter((r[2], int(r[-1] != 0)) for r in rows)
    assert len(rows) == 240
    assert hist == {0: 104, 2: 121, 3: 15}
    if args.csv:
        out = csv.writer(sys.stdout, lineterminator="\n")
        out.writerow("id j f g r s k rev pair1 pair2 pair3 kind chi_b chi_h delta stronger".split())
        for idx, label, kind, b, h, delta in rows:
            out.writerow((idx, *label, kind, b, h, delta, int(delta != 0)))
    else:
        print("240 exterior labels; D=0,1,2,3:", *(hist[x] for x in range(4)))
        for kind in sorted({r[2] for r in rows}):
            print(kind, "zero/nonzero:", finer[kind,0], finer[kind,1])
        print("Stronger necessary conditions:", sum(hist[i] for i in (1,2,3)))
        print("No label is claimed excluded by this test.")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O")
    main()
