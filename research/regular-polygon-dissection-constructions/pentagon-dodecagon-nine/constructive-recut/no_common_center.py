"""Exact one-line radial-moment contradiction for regular pentagon/dodecagon, each area one.
No project dependencies; Python 3.9+; no floating predicate. Not a lower bound of ten.
a,b are their centered second radial moments and c,d their centered fourth radial moments.
"""
from fractions import Fraction as Q
def verify():
 def u(n):return Q(n,10**6)
 r3,s3=u(1732050),u(1732051);r5,s5=u(2236067),u(2236068)
 assert r3*r3<3<s3*s3 and r5*r5<5<s5*s5
 a0,a1=u(161856),u(161857);b0,b1=u(159223),u(159224);d0,d1=u(33817),u(33818);c=Q(8,225)
 assert a0*a0<(25+2*r5)/1125 < (25+2*s5)/1125 <a1*a1
 assert b0<(4+r3)/36<(4+s3)/36<b1
 assert d0<(17+6*r3)/810<(17+6*s3)/810<d1
 assert a0>b1
 # Under a common radial distribution, (a-b)(2s-3a-3b)=d-c and s>=a.
 # Contradiction: (c-d)>(a-b)(a+3b) gives precisely s<a.
 lower=(c-d1)-(a1-b0)*(a1+3*b1)
 assert lower>Q(5,100000)
 print('EXACT: a>b; (c-d)-(a-b)(a+3*b) >',lower,'> 1/20000')
 # Common unsigned line-distance moments would give s>=a/2; the
 # following inequality is exactly s<a/2 using a>b above.
 lower_line=3*(c-d1)-(a1-b0)*(2*a1+10*b1)
 assert lower_line>Q(1,100000)
 print('EXACT: 3(c-d)-(a-b)(2a+10b) >',lower_line,'> 1/100000')
 print('No common source/target line; normalized translation displacements span the plane.')
 print('No common-center dissection, for any finite number of measurable pieces. No nine-piece exclusion claimed.')
if __name__=='__main__':verify()
