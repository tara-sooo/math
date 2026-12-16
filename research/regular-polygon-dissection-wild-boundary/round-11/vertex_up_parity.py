#!/usr/bin/env python3
"""Recount the vertex-up R8 candidates by the parity of m=3/d.
Run: python3 vertex_up_parity.py [wild-boundary-directory].
Uses the seven archived R7/R8 masks, not any newly recomputed angular mask.
"""
import argparse
import csv
from math import isqrt
from pathlib import Path

B = 64
MASK_NAMES = (
    "round-07/hex_filter.csv",
    "round-07/hex_support_500.csv",
    "round-07/hex_support_1000.csv",
    "round-08/refine_200.csv",
    "round-08/refine_500.csv",
    "round-08/refine_1000.csv",
    "round-08/refine_1500.csv",
)

def fourth(x):
    return isqrt(isqrt(x)) if x >= 0 else 0

def load_vertex_row(path):
    with path.open() as f:
        rows = list(csv.DictReader(f))
    scale = int(rows[0]["bin_scale"])
    den = int(rows[0]["den"])
    assert B % scale == 0
    pairs = {(int(row["hex_bin"]), int(row["square_bin"])) for row in rows}
    assert pairs == {
        (h, k) for h in range(scale // 2) for k in range(3 * scale // 4)
    } and len(rows) == len(pairs)
    out = set()
    for row in rows:
        assert int(row["den"]) == den and int(row["bin_scale"]) == scale
        if int(row["hex_bin"]) == 0 and row["status"] == "excluded":
            j = int(row["square_bin"])
            out.update(range(j * B // scale, (j + 1) * B // scale))
    return den, out

def compute(root):
    filters = [load_vertex_row(root / name) for name in MASK_NAMES]
    counts = [[0, 0, 0] for _ in range(2)]
    for m in range(1, 6000):
        # d=3/m, so d^2=P/Q. R8 exact normalization.
        P, Q = 9, m * m
        km = fourth((27 * Q * Q - 1) // (4 * P * P))
        if not km:
            continue
        forbidden = set().union(*(mask for den, mask in filters if P * den * den <= Q))
        A, D = 27 * Q * Q, 4 * P * P * B ** 4
        def less(a):
            return min(km, fourth((A * a * a - 1) // D)) if a > 0 else 0
        mid = less(B * B // 2)
        masked = 0
        for j in range(3 * B // 4):
            if j in forbidden:
                continue
            a, b = j * j, (j + 1) ** 2
            masked += max(0, min(mid, less(b)) - min(mid, less(a)))
            masked += max(0, max(mid, less(B * B - a)) - max(mid, less(B * B - b)))
        row = counts[m % 2]
        row[0] += masked > 0
        row[1] += km
        row[2] += masked
    return counts

if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("root", type=Path, nargs="?", default=Path(__file__).resolve().parent.parent)
    args = parser.parse_args()
    even, odd = compute(args.root)
    total = [a + b for a, b in zip(even, odd)]
    assert total == [5998, 9666522, 2111477]
    assert even == [2999, 4832456, 1055486]
    assert odd == [2999, 4834066, 1055991]
    print("parity periods pre_mask masked")
    for label, values in (("even", even), ("odd", odd), ("total", total)):
        print(label, *values)
