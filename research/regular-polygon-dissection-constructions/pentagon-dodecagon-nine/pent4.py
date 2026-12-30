"""Last PP case. Pentagons cut into four convex diagonal parts.

Coordinates use the anisotropic scaling from turns.py. There are five
tips and five proper diagonal intersections. Exact-cover masks refer to
the eleven faces cut out by the full arrangement of five diagonals.
"""
from itertools import combinations, product
from functools import lru_cache,cmp_to_key
from turns import O,E,L,R,P_DIR
from count import D as SIDE, K, PHI, S, ROOT3, box
from strips import find_gap,orientations,eligible,copies,angle,cross

# side 0 along -36deg, next 36 etc. diagonal 0-2 horizontal.
def add(p,q):
    return (p[0]+q[0],p[1]+q[1])


def half(a):
    assert a.a%2==a.b%2==0
    return R(a.a//2,a.b//2)


points=[(O,O)]
for i in range(4):
    points.append(add(points[-1],P_DIR[(2*i-1)%10]))
D=tuple(range(5))
through={}
lengths=(R(3,-1),R(-1,1),E,L)
N=lengths[1]
for i in D:
    a,b=P_DIR[(2*i)%10]
    points.append(add(points[i],(half(a*N),half(b*N))))
for u,v in combinations(range(10),2):
    for j,(x,y) in enumerate(P_DIR):
        for l in lengths:
            if add(points[u],(half(x*l),half(y*l)))==points[v]:
                through[u,v]=(j,l)
                through[v,u]=((j+5)%10,l)
assert len(set(points))==10
allowed=set()
for i in D:
    a=i
    b=(a+1)%5
    allowed.add(frozenset((a,b)))
    ids=[j for j,q in enumerate(points) if cross(2*i,points[i],q,P_DIR)==O]
    assert len(ids)==4
    allowed.update(frozenset(t) for t in combinations(ids,2))
assert all(tuple(sorted(pair)) in through for pair in allowed)
signs=[[0 if u==O else 1 if u.positive() else -1 for u in
        [cross(2*i,points[i],q,P_DIR) for q in points]] for i in D]


def det(a,b,c):
    x,y=points[a]
    u,v=points[b]
    h,k=points[c]
    return (u-x)*(k-y)-(v-y)*(h-x)


def order(a,b):
    x,y=points[a]
    u,v=points[b]
    d=x-u if x!=u else y-v
    return 0 if d==O else 1 if d.positive() else -1


def halfhull(seq):
    q=[]
    for x in seq:
        while len(q)>1 and not det(q[-2],q[-1],x).positive():
            q.pop()
        q.append(x)
    return q[:-1]


def hull(seq):
    seq=sorted(seq,key=cmp_to_key(order))
    return tuple(halfhull(seq)+halfhull(seq[::-1]))


def inside(q,j):
    return not any((-det(q[i-1],x,j)).positive() for i,x in enumerate(q))


pieces={}
for n in range(3,11):
    for q in combinations(range(10),n):
        p=hull(q)
        if len(p)!=n or not all(frozenset((p[i-1],x)) in allowed for i,x in enumerate(p)):
            continue
        pieces[p]=tuple(through[x,p[(i+1)%n]] for i,x in enumerate(p))

atoms=[p for p in pieces if all(not ({1,-1}<=set(s[i] for i in p)) for s in signs)]
assert len(atoms)==11
masks={p:sum(1<<k for k,a in enumerate(atoms) if all(inside(p,j) for j in a)) for p in pieces}
assert min(masks.values())>0


def partitions(bits=(1<<11)-1,count=4):
    if not bits:
        if count==0:
            yield ()
        return
    if not count:return
    low=bits&-bits
    for q,m in masks.items():
        if m&low and m&bits==m:
            for rest in partitions(bits^m,count-1):
                yield (q,)+rest


def test(p,cut):
    area=R(20,4)
    @lru_cache(None)
    def options(i,d,n):
        return tuple(set(v for v in orientations(i,d,cut,P_DIR,2) if angle(v,0,10)<=n))
    def search(ts,placed):
        assert len(ts)<4, "four-part pentagon P strip found"
        gap=find_gap(ts,p,placed,area,P_DIR) if ts else ((O,O),0,5)
        if gap is None:
            high=O
            twice=O
            for t in ts:
                for j,(x,y) in enumerate(t.points):
                    if (y-high).positive():high=y
                    a,b=t.points[j-1]
                    twice+=a*y-b*x
            assert p*high*2==twice
            gap=((O,high),0,5)
        z,d,n=gap
        for i in range(4):
            if any(t.label==i for t in ts):continue
            for t in options(i,d,n):
                b=eligible(t.moved(*z),p,placed,area,P_DIR)
                if b is not None:
                    search(ts+(b,),placed+copies(b,p))
    search((),())


def main():
    # Verify the two relaxed cutoffs, the diameter bound and the number
    # of independent inputs before starting the strip recursion.
    assert (box(3)/(K*PHI*SIDE)*5-7).lo>0
    assert (box(3)/((3+ROOT3)*SIDE*S)*10-9).lo>0
    assert (SIDE*21-10).lo>0 and (box(18)-10*PHI).lo>0
    cases=list(partitions())
    assert len(pieces)==57 and len(cases)==80
    trials=0
    for sh in cases:
        cut=tuple(pieces[q] for q in sh)
        choices=[{O}|{l for d,l in q} for q in cut]
        for p in sorted({sum(c,O)*2 for c in product(*choices)}):
            if (R(18)-p*5).positive() or (p-R(5,3)).positive():continue
            test(p,cut)
            trials+=1
    print('candidate pieces',len(pieces),'four-part subdivisions',len(cases),
          'period trials',trials,'feasible',0)


if __name__=='__main__':
    main()
