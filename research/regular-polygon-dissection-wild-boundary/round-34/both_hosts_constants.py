"""Exact rational separation constants for both_hosts_exclusive.md. Python 3 stdlib."""
from fractions import Fraction as F
from math import factorial

def at(a, N):
    return sum(F((-1)**k, (2*k+1)*a**(2*k+1)) for k in range(N+1))

# Alternating arctan series and Machin's identity, then the alternating sine and
# cosine series on the used subinterval of [0, pi/2].
lo = 16*at(5, 7)-4*at(239, 6)
hi = 16*at(5, 6)-4*at(239, 7)

def ss(x, p, N):
    return sum(F((-1)**k, factorial(2*k+p))*x**(2*k+p) for k in range(N+1))

def sn(a):
    return ss(lo*a, 1, 7), ss(hi*a, 1, 6)

def cs(a):
    return ss(hi*a, 0, 7), ss(lo*a, 0, 6)

def tg(a):
    return sn(a)[0]/cs(a)[1], sn(a)[1]/cs(a)[0]

def up(n, m):
    return m*tg(F(1,m))[1]/(n*tg(F(1,n))[0])

def check(name, ok):
    assert ok, name
    print(name, "PASS")

check("n4-m5", up(4,5)<F(954,1000)**2 and (1+cs(F(1,12))[0])/2>F(982,1000))
check("n7-m8", up(7,8)<F(992,1000)**2 and (1+cs(F(1,21))[0])/2>F(994,1000))
lam = 1/(2+2*cs(F(1,5))[0])
check("n5-m7", up(5,7)<F(965,1000)**2 and 1-lam*(1-cs(F(2,15))[0])>F(975,1000))
check("pentagon-hexagon-diameters", 6*sn(F(1,3))[1]*cs(F(1,10))[1]**2 < 5*sn(F(2,5))[0])
check("n3-m6", up(3,6)<F(5,6)**2)
check("n3-m5", 9*up(3,5)<F(2512,1000)**2 and F(3,2)+1/cs(F(1,15))[1]>F(252,100))
check("n3-m4", 9*up(3,4)<F(2633,1000)**2 and 2+cs(F(1,4))[0]>F(27,10) and 2+sn(F(1,3))[0]>F(28,10))
