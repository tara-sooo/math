"""Rational inequalities for the annulus reduction. Python 3.9+."""
from fractions import Fraction as Q
from math import factorial
import re
from pathlib import Path

D=10**7
pi0=Q(314159265358979,10**14)
pi1=pi0+Q(1,10**14)
s0=Q(173205080756887,10**14)
s1=s0+Q(1,10**14)
assert s0**2<3<s1**2

def trig(x,b,n):
    return sum((-1)**k*x**(2*k+b)/factorial(2*k+b) for k in range(n+1))

def sinlo(x):return trig(x,1,11)
def sinhi(x):return trig(x,1,12)
def coslo(x):return trig(x,0,11)
def coshi(x):return trig(x,0,12)

def scale2(n,upper):
    if not n:
        return 4*pi1/(3*s0)
    if upper:return 2*n*sinhi(2*pi1/n)/(3*s0)
    return 2*n*sinlo(2*pi0/n)/(3*s1)

def check(path):
    cases=re.findall(r'case (\d+):r=(\d+);R=(\d+);base=(\d+);d=(\d+);phi=(\d+);',Path(path).read_text())
    assert cases
    for row in cases:
        n=int(row[0]);r,R,b,d,p=(Q(int(x),D) for x in row[1:])
        last={11:13,14:17,18:0}.get(n,n)
        assert r<=coslo(pi1/n)
        assert (R-b)**2<=scale2(n,False)
        assert scale2(last,True)<=(R+b)**2
        assert (R-b)*s0-2>=d
        assert (d*s0/2)**2+r*r>1
        assert 3*(R-b)/2>2
        if p:
            assert p-Q(1,D)<pi0/n and pi1/n<p+Q(1,D)
        else:
            assert 2*sinhi(pi1/n)<d
        print(n,last or 'infinity','ok')
check(Path(__file__).with_name('check_annulus.cpp'))
