"""Reproduce ROUND-18, using Python 3.10+ and a C++17 compiler.

Run in this directory. The only generated executable is temporary.
Use --witnesses to print all cycles reaching the displacement test.
"""
import argparse
from collections import Counter, defaultdict
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

from verify_octagon_disk import cases, evaluate, walk
from verify_octagon_rim import inspect, select
from verify_octagon_two_flats import action


def matrices(label):
    j, _, _, r, s, k, rev, *pairs = label
    u, v = [i for i in range(4) if i not in (0, j)]
    return [action(0, 2*j, r), action(2*u, 2*v, s), (1, 0),
            action(2*j, k, rev, True)] + [action(*map(int, p.split("-"))) for p in pairs]


def rows():
    """Input to the finite search, in the order of ROUND-15 --csv."""
    total = 0
    for label, links, disk, x, y, step in cases():
        kind, longer = evaluate(label, links, disk)
        if kind == "impossible":
            continue
        if select(x, y) == y:
            x, y = y, x
        typ, _, _ = inspect(label, links, x)
        ops = matrices(label)
        axis = next(b for d, b in ops if d < 0)
        lower = {"LLb": 12, "HHHH-opposite": 12, "HHHH-equal": 14}.get(typ, 10)
        total += 1
        a = [total, longer or 0, int(typ == "LLb"), lower, label[0]]
        for d, b in ops:
            diff = b - (axis if d < 0 else 0)
            assert diff % step == 0
            a.append(2*(d < 0) + (diff//step) % 2)
        assert a[7] == 0  # first cross
        seen = []
        for vertices in (disk, x, y):
            a.append(len(vertices))
            for u, i in walk(links, min(vertices)):
                a.extend([u, (i+1)*(1 if links[i][0] == u else -1)])
                seen.append(i)
        assert sorted(seen) == list(range(14))
        yield " ".join(map(str, a)) + "\n"
    assert total == 240


def norm41(c):
    """Reduce C*conj(C) in Z[zeta,h] via zeta -> 3 and h -> 7."""
    def value(direction):
        return sum(a * (1 if j < 4 else 7) * pow(3, direction*(j%4) % 8, 41)
                   for j, a in enumerate(c))
    return value(1) * value(-1) % 41


def displacement(cycle, bands):
    """Coefficients of the Laurent polynomial in exp(i*pi*alpha/4).

    Each cycle may be reflected independently to read it counterclockwise.
    Begin with the first edge pointing east.
    """
    terms = defaultdict(lambda: [0]*8)
    r = q = 0
    for flag, constant, slope in cycle:
        b = bands[flag//2]
        c = terms[q]
        j, s = r % 4, (1 if r % 8 < 4 else -1)
        if b <= 1:  # 1-h or 1
            c[j] += s
        if b != 1:  # 1-h or h
            c[4+j] += -s if b == 0 else s
        r += 4 - constant
        q -= slope
    assert (r, q) == (8, 0)
    return {k: tuple(c) for k, c in terms.items() if any(c)}


def witness(line):
    header, *blocks = line.split(" |")
    key, t, *lengths = map(int, header.split()[1:])
    assert 1 <= key <= 240 and len(lengths) == 7 and sum(lengths) == t
    bands = [b for b, n in enumerate(lengths) for _ in range(n)]
    cycles = [[tuple(map(int, token.split(","))) for token in block.split()]
              for block in blocks]
    assert len(cycles) == 4 and all(len(c) >= 3 for c in cycles)
    assert sorted(f//2 for c in cycles for f, _, _ in c) == list(range(t))
    polys = [displacement(cycle, bands) for cycle in cycles]
    # Only zero and nonzero, or inequality of two norms, is needed.
    # Equal residues are inconclusive. Never drop a term merely mod 41.
    for size in (1, 2):
        for p, poly in enumerate(polys):
            if len(poly) != size:
                continue
            values = {q: norm41(c) for q, c in sorted(poly.items())}
            a, b = (list(values.values()) + [0])[:2]
            if a != b:
                return t, key, p, values
    raise AssertionError(f"No displacement obstruction for {line}")


# Counts are checked after enumeration. None is used to prune the search.
# N, disk, alignments, four cycles, balance, parity, total turn
EXPECTED = {
    12: (0, 0, 0, 0, 0, 0, 0),
    14: (0, 0, 0, 0, 0, 0, 0),
    16: (8, 4, 3760, 0, 0, 0, 0),
    18: (48, 20, 31468, 4, 0, 0, 0),
    20: (487, 99, 163236, 142, 0, 0, 0),
    22: (2966, 499, 780916, 1226, 0, 0, 0),
    24: (11267, 2200, 3781258, 9626, 12, 4, 0),
    26: (32684, 7304, 15463458, 61446, 66, 26, 0),
    28: (78847, 18807, 60037620, 306201, 232, 86, 0),
    30: (168144, 43702, 188550130, 1211831, 792, 270, 0),
    32: (325749, 86368, 584560882, 4461071, 2452, 870, 2),
    34: (588291, 166791, 1547471716, 13900983, 5876, 2294, 10),
    36: (1001683, 283771, 4080414156, 41852107, 13082, 4736, 12),
}


def verify(outputs, limit, verbose):
    totals = {t: [0]*7 for t in EXPECTED if t <= limit}
    labels = 0
    failures = Counter()
    seen = []
    for batch in outputs:
        for line in batch.splitlines():
            if line.startswith("labels "):
                labels += int(line.split()[1])
            elif line.startswith("P "):
                t, key, p, values = witness(line)
                failures[t] += 1
                seen.append((t, key, line, p, values))
            else:
                t, *counts = map(int, line.split())
                assert len(counts) == 7
                for j, count in enumerate(counts):
                    totals[t][j] += count
    assert labels == 240
    if verbose:
        for _, _, line, p, values in sorted(seen):
            print(line)
            print("piece", p, "squared norms mod 41", values)
    print("T tuples disk alignments four balance parity turn excluded open")
    for t, counts in totals.items():
        assert tuple(counts) == EXPECTED[t], (t, counts)
        assert counts[-1] == failures[t]
        print(t, *counts, failures[t], counts[-1] - failures[t])


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--limit", type=int, choices=EXPECTED, default=36)
    parser.add_argument("-j", type=int, default=1, help="number of parallel batches")
    parser.add_argument("--witnesses", action="store_true")
    parser.add_argument("--cxx", default="c++")
    args = parser.parse_args()
    if not 1 <= args.j <= 240:
        parser.error("choose 1 to 240 batches")
    assert (3**4 + 1) % 41 == (2*7**2 - (3 - 3**3 - 1)) % 41 == 0
    data = list(rows())
    with TemporaryDirectory() as tmp:
        exe = Path(tmp) / "pairings"
        src = Path(__file__).with_name("octagon_pairings.cpp")
        subprocess.run([args.cxx, "-O3", "-std=c++17", str(src), "-o", str(exe)],
                       check=True)

        def run(i):
            return subprocess.run([str(exe), str(args.limit)], text=True,
                                  input="".join(data[i::args.j]), stdout=subprocess.PIPE,
                                  check=True).stdout

        with ThreadPoolExecutor(max_workers=args.j) as pool:
            verify(pool.map(run, range(args.j)), args.limit, args.witnesses)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O")
    main()
