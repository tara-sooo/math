"""Exact finite residual check for A17 (no angle or owner-word cutoff).
Run: python3 route-a-round-04-check.py
No external packages. Only the finite-rotation surviving determinant regime.
"""
from itertools import product, combinations
from collections import Counter, defaultdict

# Both boundary lists run in the same cyclic orientation. m and e already paired.
EDGES = [('X','r1'), ('r2','Y'), ('Y','r3'), ('r3','Z'),
         ('Z','r4'), ('r4','X'), ('c1','s1'), ('s1','c2'),
         ('c2','s2'), ('s2','c3'), ('c3','s3'), ('s3','c0')]
ROWS = [i//2 for i in range(12)]
# Remaining boundary row lengths as integer coefficients of (1,a).
TOTALS = [(2,-1), (2,0), (2,0), (0,1), (0,1), (0,1)]


def match(indices):
    if not indices:
        yield ()
        return
    i = indices[0]
    for k in range(1,len(indices)):
        j = indices[k]
        for rest in match(indices[1:k]+indices[k+1:]):
            yield ((i,j),)+rest


def cycle_zero_obstruction(pairs):
    """Even row-cycle alternating sum must vanish. Return row0's cycle/sum."""
    adj = [[] for _ in TOTALS]
    for i,j in pairs:
        u,v = ROWS[i], ROWS[j]
        adj[u].append(v); adj[v].append(u)
    assert all(len(n)==2 for n in adj)
    prev,cur = None,0
    seq=[]
    while cur not in seq:
        seq.append(cur)
        nxt=adj[cur][0] if adj[cur][0]!=prev else adj[cur][1]
        prev,cur=cur,nxt
    assert cur==0
    assert len(seq)%2==0
    c=tuple(sum((-1)**k*TOTALS[r][j] for k,r in enumerate(seq)) for j in range(2))
    assert c!=(0,0)  # a is irrational
    return tuple(seq),c


def colorings(kind):
    # Y=0; the two S-corner paths P,Q=1,2; root-bearing cycles=3,4.
    # Relabel P to contain c0. Every other root-bearing cycle contains a T root;
    # r1,r2 are already in P/Q, leaving at most two such cycles.
    for (p,) in combinations(range(1,4),1):
        cs=[1]+[1 if i==p else 2 for i in range(1,4)]
        for rr in sorted({(cs[0],cs[1]),(cs[1],cs[0])}):
            for fork in (range(3) if kind=='fork' else [-1]):
                for vals in product(range(5),repeat=5):
                    rt=[*rr,*vals[:2]]; rs=list(vals[2:])
                    if fork>=0 and rs[fork]!=0:continue
                    seen=[]
                    for c in rt+rs:
                        if c>=3 and c not in seen:seen.append(c)
                    if seen!=list(range(3,3+len(seen))):continue
                    # B2/F4 component balance, including sole branch q in Y.
                    w=Counter({0:12-(12 if kind=='fork' else 6),1:-6,2:-6})
                    for c in rt:w[c]+=6
                    for i,c in enumerate(rs):
                        if i!=fork:w[c]-=6
                    if any(w.values()):continue
                    yield ({'X':0,'Y':0,'Z':0,
                            **{f'r{i+1}':v for i,v in enumerate(rt)},
                            **{f's{i+1}':v for i,v in enumerate(rs)},
                            **{f'c{i}':v for i,v in enumerate(cs)}},fork)


def compatible(co,i,j,d):
    # All same-placement transports preserve linear orientation, so SWAP
    # clockwise endpoint roles. All cross-placement transports have det d.
    swap=((i<6)==(j<6)) or d==-1
    u=EDGES[i];v=EDGES[j][::-1] if swap else EDGES[j]
    # A1: one common endpoint bijection, component colors preserved.
    if any(co[x]!=co[y] for x,y in zip(u,v)):return False
    # A1: an endpoint trace from a physical vertex to itself is a nonempty
    # nonbacktracking closed walk; impossible in a tree (Y,P,Q).
    if any(x==y and co[x]<3 for x,y in zip(u,v)):return False
    return True


def main():
    matches=list(match(list(range(12))))
    assert len(matches)==10395
    print('terminal perfect matchings:',len(matches))
    union=set()
    for kind in ('interior','fork'):
        ncolor=npass=0; survivors=set()
        for co,fork in colorings(kind):
            ncolor+=1
            for d in (-1,1):
                c=(co['c0'],co['c1'])
                if (co['r1'],co['r2'])!=(c if d==1 else c[::-1]):continue
                # Precompute compatible pairs; all 12!/(2^6 6!) matchings retained.
                ok={(i,j) for i in range(12) for j in range(i+1,12)
                    if compatible(co,i,j,d)}
                for m in matches:
                    if all(p in ok for p in m):
                        npass+=1;survivors.add(m)
        print(kind,'weight/color records:',ncolor,'passing signed records:',npass,
              'distinct pairings:',len(survivors))
        assert (ncolor,npass,len(survivors))==((310,10,6) if kind=='interior' else (396,14,6))
        union.update(survivors)
    assert len(union)==6
    for m in sorted(union):
        seq,c=cycle_zero_obstruction(m)
        print(m,'even cycle rows',seq,'alternating sum',c)
    print('PASS: all residual pairings algebraically inconsistent (no positivity test).')


if __name__=='__main__':main()
