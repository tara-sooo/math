"""Check equality of motions induced by whole precursor parts.
All tests deliberately overapproximate the possible poses and phases.
"""
from itertools import combinations, product
from count import (ROOT3,D,S,K,Y,BASE,CAP,PHI,box,F,frame,red_tiles,
                   measured,all_strips,pairs)


def minus(u,v):
    return u[0]-v[0],u[1]-v[1]


def plus(u,v):
    return u[0]+v[0],u[1]+v[1]


def linear(m,z):
    a,b,c,d = m
    x,y = z
    return a*x+b*y,c*x+d*y


def uncertain_zero(u):
    return u.lo <= 0 <= u.hi


def congruences(source,target):
    """All vertex correspondences. False positives would only weaken pruning."""
    x,y = minus(source[1],source[0])
    norm = x*x+y*y
    n = len(source)
    assert n == len(target)
    for j in range(n):
        for step in (-1,1):
            p,q = minus(target[(j+step)%n],target[j])
            for r in (-1,1):
                a = (x*p+r*y*q)/norm
                b = (x*q-r*y*p)/norm
                mat = (a,-r*b,b,r*a)
                v = minus(target[j],linear(mat,source[0]))
                if not uncertain_zero(a*a+b*b-1):
                    continue
                if all(uncertain_zero(w) for h,z in enumerate(source)
                       for w in minus(plus(linear(mat,z),v),target[(j+h*step)%n])):
                    yield mat,v


def parts():
    m = (K+S/2)/2
    tip = (m,-Y-S*(1-PHI*PHI/4).root())
    red = {'B':BASE,'C':(BASE[0],tip,BASE[1])}
    a = D/2
    b = (1+ROOT3)*D/2
    c = (2+ROOT3)*D/2
    q = [(-a,-c),(a,-c),(b,-b),(c,-a),(c,a),(b,b),
         (a,c),(-a,c),(-b,b),(-c,a),(-c,-a),(-b,-b)]
    h = (ROOT3*a,a)
    return red,[q[5:9],[q[4],q[5],h],q[:5]+[h],[q[5],*q[8:],q[0]]]


def poses(period,row,tilt,data):
    red,blue = parts()
    p,w,l,c = frame(period,tilt)
    mat = (c,l,l,-c)
    r = {k:list(congruences(red[k[0]],q)) for k,q in red_tiles()}
    b = {t.label:list(congruences([(measured(x),measured(y)) for x,y in t.points],
                                 blue[t.label])) for t in row}
    assert all(len(v)==2 for v in r.values())
    assert [len(b[j]) for j in range(4)] == [2,6,1,1]
    out = {}
    for key,_,interval in data:
        j,m = key[3:]
        candidates = []
        for (a,v),(u,z) in product(r[key[:3]],b[j]):
            col = tuple(x for e in [a[:3:2],a[1::2]] for x in linear(u,linear(mat,e)))
            start = plus(z,linear(u,minus(linear(mat,v),(p*m,box(0)))))
            speed = linear(u,(-p,box(0)))
            candidates.append((col,start,speed))
        out[key] = interval,candidates
    return out


def maybe_equal(left,right,a,b):
    for x,y in zip(a[0],b[0]):
        if not uncertain_zero(x-y):
            return False
    # Both coordinates of offset + slope*phase must contain zero.
    # Evaluate the directed linear inequalities for nonnegative phase.
    for c,v in zip(minus(a[1],b[1]),minus(a[2],b[2])):
        for x,y in [(c.lo,v.lo),(-c.hi,-v.hi)]:
            if y > 0:
                right = min(right,F(-x,y))
            elif y < 0:
                left = max(left,F(-x,y))
            elif x > 0:
                return False
    return left <= right


def main():
    checked = possible = 0
    for period,rows in all_strips():
        for i,row in enumerate(rows):
            for tilt in (-1,1):
                data = list(pairs(period,row,tilt))
                pp = poses(period,row,tilt,data)
                for k,h in combinations(pp,2):
                    (s,t),a = pp[k]
                    (u,v),b = pp[h]
                    left,right = max(s,u,0),min(t,v,1)
                    if left > right:
                        continue
                    for f,g in product(a,b):
                        checked += 1
                        if maybe_equal(left,right,f,g):
                            possible += 1
                            print(period,i,tilt,k,h)
    assert checked > 0 and possible == 0
    print("compared:",checked,"unresolved:",possible)


if __name__ == '__main__':
    main()
