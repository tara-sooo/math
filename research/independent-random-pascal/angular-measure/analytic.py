"""Exact rational checks of the inherited quadratic threshold and upper bound."""
from fractions import Fraction as F
from verify import power,Q

def require(x):
    if not x:raise ArithmeticError('failed exact inequality')

r0,r1=F('0.6411987267763'),F('0.6411987267764')
def poly(r):return 9*r**4-4*r**3-6*r**2+2
require(poly(r0)>0>poly(r1))
require(1-2*r1**3>0)
print('p_star bracket:',(1-r1)/2,(1-r0)/2)
for p,s in [(F(7,40),F(21,5)),(F(3,20),F(23,5))]:
    require((p*p*(2-p))**s.denominator*2**s.numerator>1)
    print('simple amplification cutoff:',p,s,'PASS')
p=F(1,8);q=1-p;s=F(23,5);rhi=F(7,20)
require(rhi**9>(p/q)**5)
A=F(Q,power(F(1,2),s)[1]);B=F(power(1/(1+rhi),s-1)[0],Q)
L=p*A*(2*p*q+p*p*A*B)
require(L>1)
print('stronger amplification cutoff:',p,s,'L lower',L,'PASS')
