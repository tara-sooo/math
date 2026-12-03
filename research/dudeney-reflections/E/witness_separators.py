"""E5 exact algebraic certificate for the known four-piece construction."""
import json
import sympy as S

h,q=S.symbols('h q', real=True)
R=S.Rational
G=S.groebner([h*h-3,4*q*q-6*q+3-h],q,h,domain=S.QQ)
hlo,hhi=R(1732,1000),R(1733,1000)
qlo,qhi=R(254,1000),R(255,1000)
# h=sqrt(3), q=(3-sqrt(4h-3))/4; monotonicity of squaring on R>=0.
assert hlo*hlo<3<hhi*hhi
assert 0<3-4*qhi<3-4*qlo
assert (3-4*qhi)**2<4*hlo-3<4*hhi-3<(3-4*qlo)**2

def rem(x): return S.Poly(G.reduce(S.expand(x))[1],q,h,domain=S.QQ)

def sign(x):
    p=rem(x)
    if p.is_zero:return 0
    lo=hi=R(0)
    for (j,k),c in p.terms():
        a,b=qlo**j*hlo**k,qhi**j*hhi**k
        lo+=min(c*a,c*b);hi+=max(c*a,c*b)
    assert lo>0 or hi<0,(p.as_expr(),lo,hi)
    return 1 if lo>0 else -1

def V(x,y):return S.Matrix([x,y])
def det(u,v):return u[0]*v[1]-u[1]*v[0]
def side(a,b,x):return det(b-a,x-a)
def eq(u,v):return all(rem(z).is_zero for z in u-v)
def pairs(poly):return zip(poly,poly[1:]+poly[:1])
def area(poly):return sum(det(x,y) for x,y in pairs(poly))/2

d=(3-4*q)/2;e=h-d
L=V(-q,h*(1-q));M=V(0,0);P=V(d,0);X=V(d,h/2)
T=2*X-L;F=V(h,0);Y=F-X;Q=V(e,0);RR=-L
J=V(-e,0);H=V(-e,h/2);O=V(-e,h);N=V(d,h);K=V(d-e,h)
source=[[L,M,P,X],[X,P,F,T],[Q,Y,F],[M,RR,Y,Q]]
target=[[L,M,P,X],[X,N,K,L],[O,H,K],[M,L,H,J]]
# Strictly convex cyclic lists; each directed edge supports the hull.
convex_checks=0
for poly in source+target:
    for i,(a,b) in enumerate(pairs(poly)):
        for j,z in enumerate(poly):
            if j not in (i,(i+1)%len(poly)):
                assert sign(side(a,b,z))==1
                convex_checks+=1
# Triangle/square containment of every vertex, hence of convex hulls.
contain_checks=0
for poly in source:
    for z in poly:
        for a,b in pairs([L,RR,T]):
            assert sign(side(a,b,z))>=0;contain_checks+=1
for poly in target:
    for z in poly:
        for expr in [z[0]+e,d-z[0],z[1],h-z[1]]:
            assert sign(expr)>=0;contain_checks+=1
# Three cuts suffice for all pairwise interior-disjointness in each layout.
sep_checks=0
def separate(polys,positive,negative,f):
    global sep_checks
    for i in positive:
        for z in polys[i]:assert sign(f(z))>=0;sep_checks+=1
    for i in negative:
        for z in polys[i]:assert sign(f(z))<=0;sep_checks+=1
separate(source,[0,1],[2,3],lambda z:z[1])
separate(source,[1],[0],lambda z:z[0]-d)
separate(source,[2],[3],lambda z:z[0]-e)
separate(target,[2],[0,1,3],lambda z:side(H,K,z))
separate(target,[1],[0,3],lambda z:side(L,X,z))
separate(target,[0],[3],lambda z:side(L,M,z))
# Nonzero directed line vectors; each listed cut separates two groups.
for a,b in [(H,K),(L,X),(L,M)]:assert any(sign(z)!=0 for z in b-a)
# Actual maps, no reflection restriction needed for the lower-bound theory.
maps=[lambda z:z,lambda z:2*X-z,lambda z:z-2*Y,lambda z:-z]
for f,src,dst in zip(maps,source,target):
    assert len(src)==len(dst)
    assert all(any(eq(f(z),w) for w in dst) for z in src)
    assert all(any(eq(f(z),w) for z in src) for w in dst)
# Shoelace uses convex order established above, not a solver assertion.
for src,dst in zip(source,target):
    assert sign(area(src))>0 and rem(area(src)-area(dst)).is_zero
assert rem(area([L,RR,T])-3).is_zero
assert rem((d+e)*h-3).is_zero
assert rem(sum(map(area,source))-3).is_zero
assert rem(sum(map(area,target))-3).is_zero
# The similarity from the original side-2 triangle has length multiplier sqrt(h).
assert rem(q*q+h*h*(1-q)**2-h).is_zero
assert eq(F,(1-q)*T+q*RR)
assert eq(Y,(R(1,2)-q)*T+(R(1,2)+q)*RR)
assert eq(L,H+(1-2*q)*(K-H))
print(json.dumps(dict(strict_convexity=convex_checks,containment=contain_checks,separation=sep_checks,
    signed_area_total='3',maps=4,radical_intervals='exact rational'),sort_keys=True))
