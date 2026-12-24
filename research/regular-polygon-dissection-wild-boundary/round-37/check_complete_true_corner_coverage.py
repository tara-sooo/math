#!/usr/bin/env python3
"""Coverage and zero-live checks for the actual true-corner chart certificates.
Run in round-37 with the four public ledgers listed below. This verifies their
combinatorial coverage, not the mathematical validity or replay of each predicate.
"""
from pathlib import Path
here = Path(__file__).resolve().parent
files = ["one_corner_partial_306_shards.txt",
         "one_corner_expanded_319_macroshards.txt",
         "one_corner_last_macro_17_of_24.txt",
         "one_corner_final_seven_affine_jet_regions.txt"]
macro = set()
fine = {}
nrows = []
def counts():
    def cov(cells, d=0, b=0):
        if (d,b) in cells: return True
        if not any(e>d and v%(1<<d)==b for e,v in cells): return False
        return cov(cells,d+1,b) and cov(cells,d+1,b+(1<<d))
    out = []
    for m in range(5):
        for s in range(8):
            for k in range(8):
                if (m,s,k) in macro: continue
                if not all(cov(fine.get((m,s,j),set())) for j in range(k,128,8)):
                    out.append((m,s,k))
    return 320-len(out),out
for phase, name in enumerate(files):
    count = 0
    for line in (here/name).read_text().splitlines():
        t = line.split()
        if not t or t[0].startswith('#'): continue
        if not t[0].isdigit(): t = t[1:]
        a = list(map(int,t)); assert len(a) in (13,15)
        m,s,j,parts = a[:4]
        assert m in range(5) and s in range(8) and parts in (8,128) and 0<=j<parts
        assert min(a)>=0 and a[-2]==0
        d,b = a[4:6] if len(a)==15 else (0,0)
        assert (parts==128 or not d) and 0<=b<(1<<d) and a[-9]==128 and a[-8]==128//parts and a[-6]>=a[-5]+a[-4]+a[-3]
        if parts==8:
            assert (m,s,j) not in macro; macro.add((m,s,j))
        else:
            z=fine.setdefault((m,s,j),set())
            assert (d,b) not in z; z.add((d,b))
        count+=1
    nrows.append(count)
    n,remaining=counts(); print(name,count,'complete macros',n,'of 320')
    assert n==[306,319,319,320][phase]
    if phase in (1,2): assert remaining==[(2,0,1)]
assert nrows==[306,152,17,10]
print('All 5 side-chart pairs x 8 reflection signatures x 8 macroshards covered. Unresolved: 0.')
