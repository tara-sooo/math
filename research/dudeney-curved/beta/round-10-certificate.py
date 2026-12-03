"""Exact rational checks for the uniform near-translation theorem (BETA42).
No floating point, no pose sampling. The proof explains why these inequalities
cover every pose; this program checks the numerical margins, not the lemmas.
"""
from fractions import Fraction as F

hlo,hhi=F(5,3),F(7,4)
assert hlo*hlo<3<hhi*hhi
R=F(6,5)               # T circumradius bound
Q=F(11,5)              # S centroid bound from id corner reachability
Y=F(16,5)              # target radius bound
assert 2/hlo==R
assert hhi/2<1          # square circumradius squared = h/2
assert 2*hhi<F('1.9')**2
ell=F(1,40)
d_big=F('0.0001')
assert 2-2*ell>F('1.9')
assert hlo*ell**2/4>d_big
assert Q==R+1 and Y==Q+1

eta=F(1,125)
eps=F(1,10**26)
eta1=F(81,10000)
assert eta+eps<eta1
mean=eta1+(R+Y)*d_big/hlo
second=2*R*eta1+eta1**2+(R**2+Y**2)*d_big/hlo
assert mean**2+second<(2-hhi)/12
print('Corner coverage and uniform nearly collinear moment contradiction: PASS')
# A substantial mixed-angle projection class (angles in radians).
angle=F(1,250)
assert R*angle+F(1,400)<eta1
assert F(1,200)<eta1
assert 4*F(1,1000)<=angle
print('Explicit mixed infinite-angle projection band: PASS')

# Number of possible lattice translations whose polygon sides meet the
# 1-neighborhood of the selected original triangle side.
rad=F(6)
assert R+1+Y<rad
count=7*(2*rad/eta+1)**2
r=F(2,10**8)
assert count.denominator==1
assert (2+4*count)*r<2
assert 2*r<eta
# Half-disk tent with radius rho: integral pi*rho^3/3 > rho^3.
rho=r/4
d_small=F(1,10**17)
assert rho**3-2*eps>2*rho*d_small
# Angular operator norm bound in the original centroid frame.
kappa=F(1,10**27)
assert R*kappa<eps
print('Noncollinear lattice packing, jump disk and strict mass gap: PASS')

# Constants in the centered near-crystallographic estimates, independent
# of the positive torus minima (which are NOT evaluated by this program).
assert (F('1.9')+2*R)/F(3,4)<6
assert 6+R<8
assert F('1.9')+2*8<18
print('Centered pose and affine offset bounds: PASS')

# Compatible infinite-angle example: r0 rational in (0,10^-30],
# zeta=(1-h*r0^2+2 i a r0)/(1+h*r0^2), a^2=h.
# |zeta-1| <= 2 a r0, angle <= 2 a r0 (arctan t <= t).
# eta=-zeta^k, k nearest pi/angle, hence |eta-1| <= angle/2.
r0max=F(1,10**30)
assert hhi<4          # a<2
assert 4*r0max<kappa
assert 2*r0max<kappa
assert hhi*r0max*r0max<1  # negative-h conjugate denominator positive
# The negative-h conjugate of Re zeta is (1+h*r0^2)/(1-h*r0^2)>1.
# This strict inequality follows symbolically from h>0 and r0>0.
print('Compatible infinite-angle example inequalities: PASS')
print('ALL EXACT RATIONAL CONSTANT CHECKS PASSED')
