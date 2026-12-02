"""Exact rational checks for ANGULAR_RECURRENCE.md. Python stdlib only."""
from fractions import Fraction as F

# (p, s, lower bounds on 2**s, k_s, (k_s/(2-k_s))**(2/s-1)),
# the three bounds are encoded with denominator 10**6.
ROWS = [
    ('9/50', '1999/1000', 3997228, 375400, 999267),
    ('37/200', '99/50', 3944930, 383410, 985570),
    ('19/100', '39/20', 3863745, 386840, 964048),
    ('39/200', '193/100', 3810551, 394153, 950329),
    ('1/5', '19/10', 3732131, 396971, 929171),
    ('11/50', '9/5', 3482202, 414162, 861414),
    ('1/4', '17/10', 3249009, 460412, 808134),
    ('3/10', '3/2', 2828427, 504229, 695965),
    ('2/5', '6/5', 2297396, 620115, 586704),
]

def verify_rectangles():
    for pstr, sstr, l, k, w in ROWS:
        p, s = F(pstr), F(sstr)
        a, b = s.numerator, s.denominator
        l, k, w = [F(x, 10**6) for x in (l, k, w)]
        assert 0 < p < F(1, 2) and 1 <= s <= 2
        assert l > 0 and l**b <= 2**a
        c = 1/(2-p*l)
        assert 0 < c < 1 and 0 < k < 1 and 0 < w <= 1
        assert (1-k)**2 >= 1-c*c
        assert w**a <= (k/(2-k))**(2*b-a)
        margin = c+4*p*(1-p)*(s/2)**2*k*w-1
        assert margin > 0
        print('rectangle', p, s, 'PASS', 'margin >=', float(margin))

def verify_narrow_band():
    delta = F(1, 10**6)
    p0, p1 = F(1789, 10000), F(18, 100)
    rho0, rho1 = 1-2*p0, 1-2*p1
    c0, v0 = 1/(2*rho0), 4*p0*(1-p0)
    clo = c0-3*delta
    khi = (1-clo)/v0+2*delta
    klo, dlo, sqrt_ehi = F(37243, 100000), F(4783, 10000), F(583, 10000)
    assert 0 < clo < 1 and 0 < klo <= khi < 1
    assert (1-klo)**2 >= 1-clo**2
    assert clo/(2-klo) >= dlo
    assert khi-clo**2/(2-khi) <= sqrt_ehi**2
    assert dlo > 2*sqrt_ehi
    Llo = (dlo-2*sqrt_ehi)**2
    assert Llo > F(1, 10)
    # e^4 > 40 from a finite Taylor sum; used for log(4/Llo)<4.
    fact = 1
    exp4lower = F(1)
    for j in range(1, 7):
        fact *= j
        exp4lower += F(4**j, fact)
    assert exp4lower > 40
    margin = clo+v0*(klo-2*delta)+p0*v0*rho1**2*(1-delta)*Llo*(1-4*delta)/2-1
    assert margin > 0
    print('narrow band p in [0.1789, 0.18] PASS', 'margin >=', float(margin))
    c18 = 1/(2*rho1)-5*delta
    k18 = F(375, 1000)
    assert 0 < c18 < 1 and (1-k18)**2 >= 1-c18**2
    margin2 = c18+4*p1*(1-p1)*(k18-2*delta)-1
    assert margin2 > 0
    print('narrow band p in [0.18, 0.5) PASS', 'margin >=', float(margin2))

if __name__ == '__main__':
    verify_rectangles()
    verify_narrow_band()
    print('ALL EXACT RATIONAL CHECKS PASS')
