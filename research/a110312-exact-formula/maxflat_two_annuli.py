"""Signed square census for two mixed annuli at W=8. Exact arithmetic."""
from itertools import combinations
from eight_nocross_square import match, vertex


def run():
    deals=[]
    profile=opposite=positive=0
    for cuts3 in combinations(range(1,8),3):
        cuts=(0,)+cuts3
        side=[max(j for j in range(4) if cuts[j]<=i) for i in range(8)]
        for pairs in match(list(range(8))):
            z=[None]*8
            for v,(i,j) in enumerate(pairs): z[i]=z[j]=v
            A=[[0]*4 for _ in range(4)]
            for i in range(8): A[side[i]][z[i]]+=1
            feasible=None
            for det in range(16):
                adj=[[] for _ in range(8)]
                for v,(i,j) in enumerate(pairs):
                    for b in (0,1):
                        x=(i+b)%8
                        y=(j+(b if (det>>v)&1 else 1-b))%8
                        adj[x].append(y); adj[y].append(x)
                C=[]; done=set()
                for i in range(8):
                    if i in done: continue
                    Q=[i]; c=[]
                    while Q:
                        y=Q.pop()
                        if y in done: continue
                        done.add(y);c.append(y)
                        Q.extend(adj[y])
                    C.append(c)
                if sorted((len(c),sum(y in cuts for y in c)) for c in C)!=[(1,0),(1,0),(3,2),(3,2)]: continue
                profile+=1
                p,q=(c[0] for c in C if len(c)==1)
                if (side[p]-side[q])%4!=2: continue
                opposite+=1
                if feasible is None:
                    live=set()
                    for sz in range(1,5):
                        for S in combinations(range(4),sz): live |= vertex(A,S) or set()
                    feasible=len(live)==4
                if not feasible: continue
                positive+=1
                deals.append((''.join(str(side.count(i)) for i in range(4)),
                              ''.join(map(str,z)), format(det,'04b')))
    assert deals==[
        ('1313','01120233','0101'),('1313','01220331','0011'),
        ('3131','00121332','0110'),('3131','01123302','0101')], deals
    print('tested, profile, opposite roots, positive:',58800,profile,opposite,positive)
    for row in deals: print(*row)

if __name__=='__main__': run()

