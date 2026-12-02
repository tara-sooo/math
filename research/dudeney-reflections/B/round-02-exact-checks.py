"""Finite exact regressions for B2, no numerical approximations or dependencies.

Only tests the stated scalar subfamilies and parity conditions, not all dissections.
Run with Python 3: python research/dudeney-reflections/B/round-02-exact-checks.py
"""
from fractions import Fraction as Q
from itertools import product


def pairings(xs):
    if not xs:
        yield ()
        return
    a, *rest = xs
    for j, b in enumerate(rest):
        for tail in pairings(rest[:j] + rest[j+1:]):
            yield ((a, b),) + tail


def unique_solution(rows, n):
    """RREF for equalities in n variables. Return unique solution, None if inconsistent.
    The tiny families checked here have no consistent rank-deficient systems.
    """
    a = [[Q(x) for x in row] for row in rows]
    r = 0
    for c in range(n):
        p = next((i for i in range(r, len(a)) if a[i][c]), None)
        if p is None:
            continue
        a[r], a[p] = a[p], a[r]
        d = a[r][c]
        a[r] = [x/d for x in a[r]]
        for i in range(len(a)):
            if i != r:
                d = a[i][c]
                a[i] = [x-d*y for x,y in zip(a[i],a[r])]
        r += 1
    if any(not any(row[:n]) and row[n] for row in a):
        return None
    assert r == n, ('rank-deficient', rows)
    return tuple(a[i][n] for i in range(n))


def evaluate(form, sol):
    return sum(x*y for x,y in zip(form[:-1],sol))+form[-1]


def test_family(F, outside):
    # Normalize all residual lengths by a. Each form is coefficients + constant.
    if outside == 'root':
        n = 1
        forms = [(0,1)]*(2*F)+[(1,0),(-1,1)]
        expected = (Q(1,2),)
    else:
        assert F >= 1
        n = 2
        forms = [(0,0,1)]*(2*F-1)+[(1,0,0),(0,1,0),(1,1,0)]
        expected = (Q(1,2),Q(1,2))
    total=good=0
    for matching in pairings(list(range(len(forms)))):
        total += 1
        rows = []
        for i,j in matching:
            diff=[x-y for x,y in zip(forms[i],forms[j])]
            rows.append(diff[:-1]+[-diff[-1]])
        sol = unique_solution(rows,n)
        if sol is not None and all(evaluate(form,sol)>0 for form in forms):
            good += 1
            assert sol == expected, (F,outside,matching,sol)
    expected_count = 3 if F==2 else 1
    assert good == expected_count
    return total,good


def angle_pairs(cycle):
    return sorted(tuple(sorted((x,y))) for x,y in zip(cycle,cycle[1:]+cycle[:1]))


def main():
    total = good = 0
    for F in range(3):
        for outside in ('root','flat'):
            if F==0 and outside=='flat':
                continue
            t,g=test_family(F,outside)
            total+=t;good+=g
            print(f'F={F}, outside={outside}: {g}/{t} positive labelled pairings')
    print(f'Total: {good}/{total}; all surviving unknown shorts equal a/2')
    assert total==37 and good==9
    # Round-1 angle-only countermodel: exact unordered side-end angle pairs.
    tri=(2,3,4,3); square_bottom=(3,3,2,4)
    assert sorted(tri)==sorted(square_bottom)
    assert angle_pairs(tri)!=angle_pairs(square_bottom)
    print('B1 angle multiset survivor rejected by adjacent-angle pairs')
    # A4 scalar surviving matching, clockwise role parity (0=start,1=end).
    roles={'x1':0,'x2':1,'y1':1,'y2':0,'z1':0,'z2':1}
    tracks=[('x1','y1',0,1),('x2','z2',0,2),('y2','z1',1,2)]
    valid=[]
    for p in product(range(2),repeat=3):
        if all((roles[x]^roles[y]) == (1^p[i]^p[j]) for x,y,i,j in tracks):
            valid.append(p)
    assert valid==[(0,0,1),(1,1,0)]
    print('A4 reversing arm parities:',valid)
    # F3/B1 marked VD edge budget; enumerates loose count bounds only.
    for F in range(3):
        mmax=max((15+bt+bs+2*(it+is_)-F)//2+2*F
                 for it in range(2) for is_ in range(3)
                 for bt in range(3,5-it) for bs in range(5-is_)
                 if F<=it+is_ and (F!=2 or (bt,bs)==(3,2)))
        assert mmax==[13,14,16][F]
        print(f'F={F}: marked angle-core edge bound {mmax}')


if __name__=='__main__':
    main()
