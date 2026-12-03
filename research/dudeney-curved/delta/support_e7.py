#!/usr/bin/env python3
"""Exact symbolic E=7, (3,2,2) isosceles center-graph enumeration.
No floating point and no geometric feasibility claim.
Center 0=apex, center 1=(1,0), center 2=(cos theta,sin theta).
Linear map (k,l,d): angle k*theta/2+l*pi/2, determinant d.
Formal equality implies actual equality for every theta; formal inequality
may specialize to equality and is deliberately retained as a candidate.
"""
from itertools import combinations, permutations, product
from collections import defaultdict, Counter

I = (0, 0, 1)
PAIRS = tuple(combinations(range(3), 2))
BASE = (1, 2)
ANGLE = {(0, 1): (0, 0), (0, 2): (2, 0), (1, 2): (1, 1)}
ANGLE.update({(b, a): (k, (l+2) % 4)
              for (a,b), (k,l) in tuple(ANGLE.items())})

def compose(a, b):
    k,l,d = a
    x,y,e = b
    return k+d*x, (l+d*y)%4, d*e

def inverse(a):
    k,l,d = a
    return -d*k, (-d*l)%4, d

def maps(source, target):
    for t in (target, target[::-1]):
        for det in (1,-1):
            k,l = ANGLE[source]
            x,y = ANGLE[t]
            yield t, (x-det*k, (y-det*l)%4, det)

def compress(edges):
    adj = defaultdict(list)
    for i,(s,t,label,m) in enumerate(edges):
        adj[0,s].append((i,(1,t),m))
        adj[1,t].append((i,(0,s),inverse(m)))
    assert len(adj)==6
    assert sorted(map(len,adj.values()))==[2,2,2,2,3,3]
    seen, todo = set(), [next(iter(adj))]
    while todo:
        u = todo.pop()
        if u in seen:
            continue
        seen.add(u)
        todo.extend(v for _,v,_ in adj[u])
    if len(seen)!=len(adj):
        return None
    roots = tuple(sorted(u for u,ls in adj.items() if len(ls)==3))
    used, paths = set(), []
    for root in roots:
        for i,v,m in adj[root]:
            if i in used:
                continue
            used.add(i)
            prev,cur,q,seq = i,v,m,[i]
            while cur not in roots:
                [(j,v,n)] = [a for a in adj[cur] if a[0]!=prev]
                assert j not in used
                used.add(j)
                seq.append(j)
                prev,cur,q = j,v,compose(n,q)
            paths.append((root,cur,q,tuple(seq)))
    assert len(used)==len(edges) and len(paths)==3
    return roots, paths

def main():
    count = Counter()
    residual = []
    for p2,p3 in permutations(PAIRS,2):
        for t2,t3 in permutations(PAIRS,2):
            if any((p==BASE)!=(t==BASE) for p,t in ((p2,t2),(p3,t3))):
                continue
            for (s2,m2),(s3,m3) in product(maps(p2,t2),maps(p3,t3)):
                count["total"] += 1
                edges = ([(i,i,1,I) for i in range(3)]
                         + [(s,t,2,m2) for s,t in zip(p2,s2)]
                         + [(s,t,3,m3) for s,t in zip(p3,s3)])
                result=compress(edges)
                if result is None:
                    count["disconnected"] += 1
                    continue
                roots,paths=result
                loops=[q for a,b,q,seq in paths if a==b]
                if loops:
                    assert len(loops)==2
                    assert all(compose(q,q)==I for q in loops)
                    count["dumbbell_involutions"] += 1
                    continue
                qs=[q if a==roots[0] else inverse(q) for a,b,q,seq in paths]
                if len(set(qs))<3:
                    count["theta_equal_maps"] += 1
                    continue
                count["theta_distinct_maps"] += 1
                assert roots==((0,0),(1,0))
                assert {p2,p3}=={(0,1),(0,2)} and (t2,t3)==(p3,p2)
                expected_rot={I,(2,0,1),(-2,0,1)}
                expected_ref={I,(0,0,-1),(4,0,-1)}
                assert set(qs) in (expected_rot,expected_ref)
                if p2==(0,1):
                    residual.append((s2,m2,s3,m3,tuple((q,len(seq)) for a,b,q,seq in paths)))
    for key in ("total","disconnected","dumbbell_involutions","theta_equal_maps","theta_distinct_maps"):
        print(key, count[key])
    assert count==Counter(total=192,disconnected=112,dumbbell_involutions=16,
                          theta_equal_maps=52,theta_distinct_maps=12), count
    assert len(residual)==6
    for row in residual:
        print(row)
if __name__=="__main__":
    main()
