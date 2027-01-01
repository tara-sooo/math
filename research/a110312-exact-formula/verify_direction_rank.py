"""Exact sanity check only; the general proof does not enumerate directions."""
from fractions import Fraction as F
from itertools import product
from math import gcd

def rank(vectors):
    a = [[F(x) for x in row] for row in zip(*vectors)]
    out = 0
    for k in range(len(a[0])):
        i = next((i for i in range(out,len(a)) if a[i][k]), None)
        if i is None: continue
        a[out], a[i] = a[i], a[out]
        p = a[out][k]
        a[out] = [q/p for q in a[out]]
        for i in range(out+1,len(a)):
            q = a[i][k]
            a[i] = [x-q*y for x,y in zip(a[i],a[out])]
        out += 1
    return out

def times_z8(a):
    return (-a[-1], *a[:-1])

def main():
    edge = (1,0,0,0)
    opposite = (0,1,1,1) # i(1+sqrt(2))
    row = []
    for j in range(4):
        row.append((edge,opposite))
        edge,opposite = times_z8(edge),times_z8(opposite)
    ranks = [rank([row[i][k] for i,k in enumerate(bits)]) for bits in product((0,1),repeat=4)]
    assert ranks == [4,3,3,4,3,4,4,3,3,4,4,3,4,3,3,4]
    for j in range(2,5001):
        if j == 3: continue
        r = 2*j-1 if j%2 == 0 else j-(2 if j%4 == 1 else 4)
        assert 0 < r < 2*j and r%4 == 3 and gcd(r,4*j) == 1
    print("octagon ranks:",*ranks)
    print("negative-conjugate residue checks: j=2..5000 except j=3")

if __name__ == "__main__":
    main()

