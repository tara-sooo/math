"""Finite checks for ROUND-92. Python 3.10+, run without -O."""
from fractions import Fraction as Q
from itertools import combinations


def check_constants():
    # All decimals in the paper are exact rationals. Compare squares
    # after checking that the quantities being compared are positive.
    lo, hi = Q('1.736'), Q('1.773')
    u, y = Q('.242'), Q('.58')
    assert Q(22, 7)/13 < u
    assert lo**2 < Q('3.14')*(1-2*u*u/3)
    assert 2 < hi**2 and Q(22, 7) < hi**2
    assert 2*(1+3*u/4)**2 < lo**2
    assert 2*(1-u*u/8) > hi
    assert 1-u*u/2 > Q('.97')
    assert Q('1.213')-u > 0
    assert 1-u*u < (Q('1.213')-u)**2
    assert lo**2 > 2
    assert lo**2-y*y > (Q('2.213')-y)**2
    assert 4*(lo**2-y*y) > Q('1.97')**2  # derivative sign
    assert Q('1.97')**2*(hi**2-y*y) > (hi**2+u*y)**2


def check_vertices(m):
    n, s = 8*m+5, 2*m+1
    assert 4*s == n-1 and 4*s < n < 4*(s+1)
    v = [j*s for j in range(5)]
    # Normal angles in units pi/n, reduced modulo pi.
    normals = [(a+b) % n for a, b in zip(v, v[1:]+v[:1])]
    assert len(set(normals)) == 5
    far = [[] for _ in v]
    lengths = set()
    for i, j in combinations(range(5), 2):
        delta = v[j]-v[i]
        d = min(delta, n-delta)
        lengths.add(d)
        if d > s+1:
            far[i].append(j)
            far[j].append(i)
    assert lengths == {1, s, s+1, 2*s}
    assert far == [[2], [3], [0, 4], [1], [2]]
    # Angles of the vertices when v[2] is at pi, in units pi/(2n).
    assert [(4*(a-v[2])+2*n) % (4*n) for a in v] == [
        2, n+1, 2*n, 3*n-1, 4*n-2]
    assert (4*m+2-2)//2 + 2 + 2 == 2*m+4


def main():
    if not __debug__:
        raise SystemExit("Enable assertions")
    check_constants()
    for m in range(1, 10001):
        check_vertices(m)
    print("R92 rational bounds, chord classes and extreme vertices for m=1..10000")


if __name__ == "__main__":
    main()
