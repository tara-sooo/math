"""Exact integer checks. Python 3 stdlib only; no probabilistic approximation."""
from itertools import product
from math import comb

def apex(a, coins=None):
    a = list(a)
    k = 0
    while len(a) > 1:
        r = (0,) * (len(a)-1) if coins is None else coins[k:k+len(a)-1]
        k += len(a)-1
        a = [u+v if s else abs(u-v) for u,v,s in zip(a,a[1:],r)]
    return a[0]

def main():
    n = 0
    for M in (2,3,4,5,8,16,32):
        for t in range(11):
            for j in range(t+1):
                for b in product((0,1),repeat=t):
                    a = list(b); a.insert(j,M)
                    assert (apex(a)==M) == (not any(b) and comb(t,j)%2==1)
                    n += 1
    print("plateau cases:",n)
    n = 0
    for M in (2,3,8,16):
        for t in range(5):
            for j in range(t+1):
                for b in product((0,1),repeat=t):
                    a = list(b); a.insert(j,M)
                    z = [0]*(t+1); z[j]=1
                    for c in product((0,1),repeat=t*(t+1)//2):
                        assert abs(apex(a,c)-M*apex(z,c)) <= 2**t-comb(t,j)
                        n += 1
    print("coupling cases:",n)

if __name__ == "__main__":
    main()
