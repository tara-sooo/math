"""Exact polynomial checks for E four-piece witness; requires sympy."""
import sympy as s
h,q=s.symbols('h q')
G=s.groebner([h*h-3,4*q*q-6*q+3-h],q,h,domain=s.QQ)
def r(x): return G.reduce(s.expand(x))[1]
def pt(x,y): return s.Matrix([x,y])
M=pt(0,0); L=pt(-q,h*(1-q)); R=-L
d=(3-4*q)/2; e=h-d
X=pt(d,h/2); T=2*X-L; F=pt(h,0); Y=F-X
P=pt(d,0); Q=pt(e,0)
K=pt(d-e,h); H=pt(-e,h/2); J=pt(-e,0); O=pt(-e,h); N=pt(d,h)
def eq(a,b):
    assert all(r(x)==0 for x in a-b),(a,b)
def area(poly):
    return r(sum(s.det(s.Matrix.hstack(p,t)) for p,t in zip(poly,poly[1:]+poly[:1]))/2)
eq(F,(1-q)*T+q*R)
eq(Y,(s.Rational(1,2)-q)*T+(q+s.Rational(1,2))*R)
eq(L,H+(1-2*q)*(K-H))
eq(2*X-F,K); eq(-Y,H); eq(-Q,J)
eq(F-2*Y,K); eq(Q-2*Y,O); eq(Y-2*Y,H)
polys=[[L,M,P,X],[X,P,F,T],[Q,Y,F],[M,R,Y,Q]]
imgs=[polys[0],[2*X-v for v in polys[1]],[v-2*Y for v in polys[2]],[-v for v in polys[3]]]
assert r(sum(area(p) for p in polys)-h*h)==0
assert all(r(area(p)-area(t))==0 for p,t in zip(polys,imgs))
print('exact polynomial checks passed; signed area total',r(sum(area(p) for p in polys)))
