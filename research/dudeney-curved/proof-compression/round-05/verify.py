"""Small exact checks for R5 dual lemmas and row-only counterexample.
Executed 2026-12-05. Standard library only. Not a main theorem verifier.
"""
from itertools import product, combinations_with_replacement

lits = list(product(range(3), (-1, 1)))
cols = list(combinations_with_replacement(lits, 2))
n = 0
for y in product(range(-3, 4), repeat=3):
    mags = sorted({abs(t) for t in y if t})
    prev = 0
    layers = []
    for a in mags:
        z = tuple((1 if t > 0 else -1) if abs(t) >= a else 0 for t in y)
        layers.append((a-prev, z))
        prev = a
    assert tuple(sum(w*z[i] for w,z in layers) for i in range(3)) == y
    for (i,s),(j,t) in cols:
        if s*y[i]+t*y[j] >= 0:
            assert all(s*z[i]+t*z[j] >= 0 for w,z in layers)
        n += 1

m = 0
for y in product((-1,0,1), repeat=3):
    N = {(i,s) for i,s in lits if s*y[i] == -1}
    for (i,s),(j,t) in cols:
        closure = (((i,s) not in N or (j,-t) in N)
                   and ((j,t) not in N or (i,-s) in N))
        assert closure == (s*y[i]+t*y[j] >= 0)
        m += 1

# Exact coefficients of twice each leaf length in the basis (B,1).
rows = [0,0,1,1,2,2,3,4,4,5,6,6]
length = [(1,0)]*6 + [(0,2),(0,1),(0,1),(0,2),(0,1),(0,1)]
pairs = [(0,2),(1,4),(3,5),(6,9),(7,10),(8,11)]
assert sorted(i for pair in pairs for i in pair) == list(range(12))
assert all(length[i] == length[j] for i,j in pairs)
assert all((i<6) == (j<6) for i,j in pairs)
assert all(not(i<6 and rows[i]==rows[j]) for i,j in pairs)
sums = {r:tuple(sum(length[i][k] for i in range(12) if rows[i]==r)
                for k in range(2)) for r in range(7)}
assert sums == {r:(2,0) if r<3 else (0,2) for r in range(7)}
print('threshold column tests:', n)
print('ternary closure tests:', m)
print('row-only metric counterexample: exact coefficients verified; all pair bits reversed')

# Observed output:
# threshold column tests: 7203
# ternary closure tests: 567
# row-only metric counterexample: exact coefficients verified; all pair bits reversed
