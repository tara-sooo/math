"""Signed eight-interval census for the unique mixed annulus. Exact arithmetic."""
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
                if sorted((len(c),sum(y in cuts for y in c)) for c in C)!=[(2,0),(3,2),(3,2)]: continue
                profile+=1
                p,q=next(c for c in C if len(c)==2)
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
    assert [x for x in deals if x[2]!='0000']==[
        ('1313','01230312','1110'),('1313','01230231','1110'),
        ('2222','00123321','1001'),('2222','01221033','1100'),
        ('2222','01231032','0011'),('2222','01231032','1100'),
        ('3131','01232013','0111'),('3131','01231203','0111')]
    assert positive==14
    print('tested, profile, opposite roots, positive:',58800,profile,opposite,positive)
    for row in deals: print(*row)

if __name__=='__main__': run()

