"""BETA48 exact rational margin checks. No floating-point arithmetic.
The analytic cluster lemma and projection formulas are proved in round-11.md.
"""
from fractions import Fraction as F

hlo, hhi = F(5,3), F(7,4)
alo, ahi = F(13,10), F(4,3)
assert hlo*hlo < 3 < hhi*hhi
assert alo**4 < 3 < ahi**4
# Quantitative corner reachability, centered bounds.
R, ell = F(6,5), F(1,40)
assert 2*hhi < F(19,10)**2
assert 2-2*ell > F(19,10)
assert hlo*ell**2/4 > F(1,10000)
assert (F(19,10)+2*R)/F(3,4) < 6
assert 6+R < 8
assert F(19,10)+16 < 18
# Cluster test: quintic cutoff on transition interval sigma/3.
# |g'|<=30/16, |g''|<=15, |g'''|<=60 by factorizations in proof.
assert 3*F(30,16) <= 6
assert 9*15 == 135
assert 27*60 == 1620
assert 2*6+8*135 == 1092
assert 3*135+8*1620 == 13365
assert 8/hlo < 5
assert 2/hhi > 1
assert 2-ahi > F(3,5) and 2*alo-2 == F(3,5)
# Under epsilon<=sigma^3/1e5 and d<=sigma^2/1e4:
assert 4*F(1620,10**5)+4*F(135,10**4) < 1
coef = 35+4*F(13365,10**5)+4*F(1092,10**4)
assert coef < 36
sig0 = F(1,100)
assert coef*sig0 < F(3,5)
assert 7*sig0 < hlo and 14*sig0 < 2*alo
assert hhi+7*sig0 < 2 and 2*ahi+14*sig0 < 3
assert 8*sig0 < 8 and hhi+7*sig0 < 8
print('Cluster derivative margins and fixed-period obstruction: PASS')
# Uniform large/small period split.
tau = F(1,10**12)
sigma = tau**4/10**5
kappa = F(1,10**166)
d = F(1,10**110)
assert sigma == F(1,10**53)
assert sigma <= sig0 and 8*sigma < tau
assert 49*F(1,10**5) < F(1,256)
assert d == sigma**2/10**4
assert 8*kappa <= sigma**3/10**5
assert tau+8*kappa <= sig0**3/10**5
assert d <= sig0**2/10**4 and d < F(1,10000)
assert kappa <= F(1,4)
print('All offsets, explicit angle and mass gap constants: PASS')
# Near-horizontal square band (rotation about same centroid).
alpha = d/100
assert hhi/2 < 1
assert 4*ahi*alpha+4*alpha**2 < d/2
# G41 even-lambda family: mod-8 obstruction and angle estimate.
for lam in range(0,8,2):
    D = 2*lam**4+2*lam**2-1
    assert D % 8 == 7 and (3*D)%8 == 5
assert hlo-1 > F(1,4)
assert F(4,4*10**166) == kappa
print('Square tilt band and even-lambda threshold: PASS')
# Independently replay the BETA42 rational inequalities used in R10.
Y, dbig, eta1 = F(16,5), F(1,10000), F(81,10000)
mean = eta1+(R+Y)*dbig/hlo
second = 2*R*eta1+eta1**2+(R**2+Y**2)*dbig/hlo
assert mean**2+second < (2-hhi)/12
eta, eps0 = F(1,125), F(1,10**26)
assert eta+eps0 < eta1
assert R*F(1,250)+F(1,400) < eta1
assert F(1,200) < eta1
assert R+1+Y < 6
count = 7*(12/eta+1)**2
rd = F(2,10**8)
assert count == 15771007
assert (2+4*count)*rd < 2 and 2*rd < eta
rho = rd/4
assert rho**3-2*eps0 > 2*rho*F(1,10**17)
assert R*F(1,10**27) < eps0
print('BETA42 independent rational margin replay: PASS')
print('ALL EXACT RATIONAL CHECKS PASSED')
