"""Eight square boundary intervals, preserving inverse endpoint matching.
No sample widths or floating-point arithmetic. Labels start at a marked square corner.
"""
from fractions import Fraction as F
from itertools import combinations


def match(rem):
    if not rem:
        yield ()
        return
    i, *rest = rem
    for pos, j in enumerate(rest):
        for sub in match(rest[:pos] + rest[pos+1:]):
            yield ((i, j),) + sub


def vertex(A, S):
    m = [[F(a[i]) for i in S]+[F(1)] for a in A]
    for c in range(len(S)):
        piv = next((i for i in range(c,4) if m[i][c]), None)
        if piv is None: return None
        m[c], m[piv] = m[piv], m[c]
        m[c] = [x/m[c][c] for x in m[c]]
        for i in range(4):
            if i != c:
                h=m[i][c]
                m[i]=[x-h*y for x,y in zip(m[i],m[c])]
    if any(m[i][-1] for i in range(len(S),4)): return None
    x=[m[i][-1] for i in range(len(S))]
    if any(t<0 for t in x): return None
    return {j for j,t in zip(S,x) if t>0}


def run():
    counts = [0]*4
    tags=[]
    for end in combinations(range(1,8),3):
        cuts=(0,)+end
        sides=[max(j for j in range(4) if cuts[j]<=i) for i in range(8)]
        for pairs in match(list(range(8))):
            counts[0]+=1
            P=[None]*8; z=[None]*8
            for v,(i,j) in enumerate(pairs):
                P[i]=j; P[j]=i; z[i]=z[j]=v
            used=set(); C=[]
            for i in range(8):
                if i in used: continue
                q=[]
                while i not in used:
                    used.add(i);q.append(i);i=(1+P[i])%8
                C.append(q)
            if sorted((len(q),sum(v in cuts for v in q)) for q in C)!=[(2,0),(3,2),(3,2)]: continue
            counts[1]+=1
            a,b=next(q for q in C if len(q)==2)
            if (sides[a]-sides[b])%4!=2: continue
            counts[2]+=1
            A=[[0]*4 for _ in range(4)]
            for i in range(8): A[sides[i]][z[i]]+=1
            live=set()
            for sz in range(1,5):
                for S in combinations(range(4),sz):
                    live |= vertex(A,S) or set()
            if len(live)!=4: continue
            counts[3]+=1
            tags.append((''.join(str(sides.count(i)) for i in range(4)),
                         ''.join(map(str,z))))
    assert counts==[3675,18,10,6], counts
    assert set(tags)=={('1313','01230132'),('1313','01230213'),
                       ('2222','01230132'),('2222','01231023'),
                       ('3131','01230213'),('3131','01231023')}, tags
    print('all, rim profile, opposite roots, strictly positive:', *counts)
    for tag in tags: print(*tag)

if __name__=='__main__': run()

