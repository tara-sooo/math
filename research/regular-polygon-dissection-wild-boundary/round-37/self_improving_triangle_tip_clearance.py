"""Uniform self-improving equilateral-tip clearance in a unit square.
Certify three one-dimensional inequalities using rational endpoints only."""
from fractions import Fraction as F
D=1<<14
L=F(1519671,1000000);sq3=F(1732050,1000000)
assert 3*L**4<16 and sq3**2<3
assert (L-F(21,200))**2>2
def cs(j):
    return F(D*D-j*j,D*D+j*j),F(2*j*D,D*D+j*j)
def check(r,u):
    c,s=cs(0);minimum=None
    for j in range(D):
        C,S=cs(j+1)
        x=max(0,L*C-1)
        y=max(0,L*s+r*max(0,(sq3*C-S)/2)-1)
        val=x*x+y*y
        assert val>u*u, (j,r,u,val)
        if minimum is None or val<minimum: minimum=val
        c,s=C,S
    print(f'{r} => {u}: {D} rational intervals, min squared bound > {int(minimum*10**7)}/10^7')
for r,q in [(F(21,200),F(1,8)),(F(1,8),F(129,1000)),(F(129,1000),F(13,100))]:
    check(r,q)
