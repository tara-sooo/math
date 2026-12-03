"""Check exact structural consequences of the retained integer profiles."""
from profiles import *
from bounds import totals,bound

# Verify the single-component cases used by the paper proof, not their
# geometric impossibility (proved separately using actual terminal traces).
_,cases=run(6)
counts=Counter()
for part,rs,aa,bb in cases:
    if not any(t==6 for t,s in part):continue
    ap,bs=totals(part,rs,aa,bb)
    assert aa==bb==ZERO
    y=next(r for (t,s),r in zip(part,rs) if t==6)
    if (6,0) in part:
        assert part==((0,2),(0,2),(6,0))
        assert y[:3]==(2,4,0)
        assert y[4][0]==y[4][1]==0 and B(y[4])==2 and F(y[4])==0
        assert B(y[3])==F(y[3])==0
        for p,q,beta,a,b in rs[:2]:
            assert (p,q,beta)==(1,0,0) and b==ZERO
            assert a in ((0,0,1,0,0,0,0),(0,0,0,0,0,0,1))
        assert F(bs)==0
        counts['six_zero_F'+str(F(ap))]+=1
    else:
        assert part==((0,2),(6,2))
        assert y[:3]==(3,4,0)
        assert y[4]==(2,0,1,0,1,0,0)
        assert F(ap)==1 and F(bs)==0 and B(ap)==0
        assert rs[0]==(1,0,0,(0,0,0,0,0,0,1),ZERO)
        counts['six_two_F1']+=1
assert counts=={'six_zero_F0':8,'six_zero_F1':5,'six_zero_F2':2,'six_two_F1':3}
print('Single-component structural certificate:',dict(sorted(counts.items())))
# Exact radius and length inequalities; b^2=2/(3 sqrt3), radius=b.
# b<2/3 and b<5/8; both inequalities equivalent to positive comparisons.
assert 6**2<3*4**2
assert 128**2<3*75**2
# Exhaust the color-parity inference for one isolated flat. F != Y.
Y,F0='Y','F';colors=('Y','F','U','X','Z')
for x,y in product(colors,repeat=2):
    c=Counter(tuple(sorted(e)) for e in ((x,y),(F0,x),(F0,y)))
    odd={k for k,v in c.items() if v%2}
    assert (odd=={(Y,Y)})==(x==y==Y)
print('Exact radius/length inequalities and all one-flat color parities verified.')
