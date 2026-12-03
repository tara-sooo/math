"""Independent labelled Prüfer-tree check for small cases and final hexagon Y."""
from tree_angles import *
from itertools import permutations
from heapq import heapify,heappop,heappush

def labelled(D,items):
    ts=[t for t,k in items for _ in range(k)];N=len(ts)
    seq=tuple(i for i,(d,*_) in enumerate(ts) for _ in range(d-1))
    assert len(seq)==N-2
    for order in set(permutations(seq)):
        ds=[t[0] for t in ts];leaves=[i for i,d in enumerate(ds) if d==1];heapify(leaves)
        adj=[[] for t in ts]
        def link(i,j):adj[i].append(j);adj[j].append(i)
        for i in order:
            j=heappop(leaves);link(i,j);ds[i]-=1
            if ds[i]==1:heappush(leaves,i)
        link(*leaves)
        ok=True
        def visit(i,p):
            nonlocal ok
            d,w,sg,neg=ts[i];q=[visit(j,i) for j in adj[i] if j!=p];z=w+sum(q)
            if p>=0:q.append(-z)
            else:assert z==0
            if any(not 0<abs(x)<D for x in q) or sum(sg*x>0 for x in q)!=neg:ok=False
            return z
        visit(0,-1)
        if ok:yield ts,adj

def main():
    tests=set();last=[]
    for n in (5,6,8):
        _,cs=run(n)
        for part,rec,aa,bb in cs:
            for (t,s),(p,q,beta,a,b) in zip(part,rec):
                if beta:continue
                D,it=types(n,t,s,a,b)
                if sum(k for _,k in it)<=7:tests.add((D,it))
                if n==6 and (t,s)==(6,0) and a==(2,0,0,0,0,0,0) and b in ((0,0,1,1,1,0,0),(0,0,2,0,1,1,0)):
                    last.append((D,it))
    for D,it in tests:assert possible(D,it)==any(labelled(D,it))
    print('DP/labelled Pruefer agreement:',len(tests),'small tree inventories')
    for D,it in sorted(set(last)):
        count=0
        for ts,adj in labelled(D,it):
            count+=1
            C=next(i for i,(d,w,sg,neg) in enumerate(ts) if (d,w,sg,neg)==(3,-D,-1,0))
            R=next(i for i,(d,w,sg,neg) in enumerate(ts) if (d,w,sg,neg)==(3,-D,-1,1))
            assert R in adj[C]
            assert all(ts[i][0]==1 and ts[i][2]==1 for i in adj[C] if i!=R)
            for i in adj[R]:
                if i==C:continue
                assert ts[i]==(2,D+2*D//6,1,0)
                j=next(j for j in adj[i] if j!=R);assert ts[j]==(2,-D,-1,0)
                k=next(k for k in adj[j] if k!=i);assert ts[k][0]==1 and ts[k][2]==1
        assert bool(count)==possible(D,it)
        print('Final hexagon Y labelled trees:',count,it)
if __name__=='__main__':main()
