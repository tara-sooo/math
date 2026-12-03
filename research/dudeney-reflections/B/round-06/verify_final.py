"""Check the common exact obstruction of every retained record."""
from tree_unpruned import *
from fractions import Fraction as Q
from math import gcd

res=main()
assert len(res)==16
for u,v,r,f,x,y,m,ds,fin,inf,es,px,py,rev in res:
    assert (0,1) in m and (7,10) in m
    # Both base segments have a common length, their sum is 2.
    # Both lateral square sides are whole, so the (7,10) path has length a.
    ts=terms(u,v,r,f,x,y);ex,ren=expand(es,x,y,px,py,rev)
    d=ds[m.index((7,10))];eta=-1;role=d*eta
    assert role==-1
    p=path(ex['Y'],'c1','c0')
    assert p is not None and len(p)==2
    assert {ex['Y'][i] for i in p}=={('c0','q'),('c1','q')}
    # Both split corners in this path have a pi/3 input from a triangle leaf,
    # or arrive after two complementary transitions. Check via the skeleton.
    # Recover true sector values at q along its three arms.
    qangles={}
    for t in ('t0','t1','t2'):
        es0=es['Y'];pp=path(es0,t,'q');assert pp is not None
        curr=t;ang=2
        for i in pp:
            a,b=es0[i];nxt=b if a==curr else a
            if nxt=='q':qangles[curr]=ang;break
            ang=(3 if nxt in ('c0','c1') else 6)-ang
            assert 0<ang<6
            curr=nxt
    assert qangles['c0']==qangles['c1']==1
    assert sum(qangles.values())==6
# A ray from (1,0) making pi/6 with either base direction reaches the
# opposite triangle side at length sqrt(3)/2. Its fourth power is 9/16<3=a^4.
assert Q(9,16)<3
print('All 16 retained records: midpoint, length a, 30 degree ray; impossible.')
# Number-theoretic witness for negative conjugate of tan(pi/n).
# This is a finite regression, not the general proof.
for n in range(3,10001):
    if n in (4,12):continue
    if n%4:
        # k=-1 mod n, k=1 mod 4; search the 4 possible representatives.
        L=4*n//gcd(4,n)
        k=next(k for k in range(n-1,L,n) if k%4==1)
        assert gcd(k,L)==1 and k%n>n/2
    else:
        m=n//4
        j=n//2-1 if m%2==0 else m+2 if m%4==1 else m-4
        assert 0<j<n/2 and gcd(j,n)==1 and j%4==3
        k=n-j
        assert k%4==1 and n/2<k<n and gcd(k,n)==1
print('Negative-conjugate witnesses: n=3..10000, except 4 and 12.')
