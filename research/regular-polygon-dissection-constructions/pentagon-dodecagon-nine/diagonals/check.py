"""Cross-check strip records against the original four-part inventory."""
from collections import Counter
from pathlib import Path
import sys

from enumerate_cuts import (Q, all_shapes, budget, points, group, sub, dot,
                            key, ids, angles, D)

survivors = {
    1975: ((0,1,2,3),(0,3,4,5,6,7),(0,83,8,9,10,11),(83,7,8)),
    1982: ((0,1,2,3),(0,3,4,5,6,7),(0,77,11),(77,7,8,9,10,11)),
}


def inventory(pieces):
    def signature(q):
        n=len(q)
        a=angles(q)
        def cycle(i,d):
            for j in range(n):
                h=(i+d*j)%n
                delta=sub(points[q[(h+d)%n]],points[q[h]])
                yield a[h],dot(delta,delta)
        return min(tuple(cycle(i,d)) for i in range(n) for d in (1,-1))
    return sorted(map(signature,pieces))


def check(file_p,file_t):
    h=ids[Q(0,6),Q(6)]
    old=((1,2,3,4),(0,1,h),(8,9,10,11,0,h),(1,4,5,6,7,8))
    assert points[77]==(Q(12),Q())
    assert points[83]==(Q(-6),Q(0,-6))
    assert inventory(old)==inventory(survivors[1975])==inventory(survivors[1982])
    for i,s in survivors.items():
        equiv=any(key(tuple(g[x] for x in q) for q in s)==key(old) for g in group)
        assert equiv==(i==1982)

    counts=Counter()
    for i,sh in enumerate(all_shapes()):
        if i in survivors:
            assert sh==survivors[i]
        m=budget(sh,1)
        counts[len(sh),'all']+=1
        counts[len(sh),'P']+=int(m>=2)
        counts[len(sh),'T']+=int(m>=1)
    for n,row in [(2,(5,0,0)),(3,(151,6,12)),(4,(7239,2070,2546))]:
        assert tuple(counts[n,k] for k in ('all','P','T'))==row

    p=Path(file_p).read_text().splitlines()
    assert sorted(p)==['1975 48 48 0 0','1982 48 48 0 0']
    t=Counter()
    for line in Path(file_t).read_text().splitlines():
        kind,index,size,*data=line.split()
        assert kind in ('L','R') and int(size)==(4 if kind=='L' else 8)
        t[int(index),kind]+=1
    assert t==Counter({(i,k):n for i in survivors for k,n in [('L',72),('R',84)]})
    print('Both strip tests reduce to the same inventory.',sorted(t.items()))


def picture():
    # Illustration only.
    from math import sqrt
    def project(v,c):
        (a,b),(e,f)=points[v]
        return c+5.5*(a+b*sqrt(3)),190-5.5*(e+f*sqrt(3))
    out=['<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 740 366">',
         '<title>Two precursor cuts with congruent parts</title>',
         '<rect width="740" height="366" fill="#f8fafc"/>',
         '<g font-family="DejaVu Sans,sans-serif" text-anchor="middle" fill="#183048">']
    for i,c,title in [(1982,185,"A   /   original"),(1975,555,"B   /   reflected pair")]:
        out.append(f'<text x="{c}" y="29" font-size="19" font-weight="bold">{title}</text>')
        for q in survivors[i]:
            color=('#91b7f0' if len(q)==4 else '#ed7958' if len(q)==3
                   else '#8bd5c0' if 5 in q else '#ffd590')
            v=' '.join('%.4f,%.4f'%project(x,c) for x in q)
            out.append(f'<polygon points="{v}" fill="{color}" stroke="#183048" '
                       'stroke-width="1.8" stroke-linejoin="round"/>')
        for j in D:
            x,y=project(j,c)
            out.append(f'<text x="{c+1.126*(x-c):.3f}" y="{195+1.126*(y-190):.3f}" '
                       f'font-size="14">{j}</text>')
    return '\n'.join(out+['</g></svg>',''])


if __name__=='__main__':
    check(*sys.argv[1:])
    Path(__file__).with_name('cuts.svg').write_text(picture(),encoding='utf-8')
