"""Flat-free hexagon outer terminal length filter, independent of angle-word lengths.
E4.2 row-cut necessity with the exact algebraic source side b.
"""
from colored_profiles import *

@lru_cache(None)
def row_sigs(n,records,h):
    # Only row incidence and unordered color pair needed in this test.
    # Rows within the same target have equal budgets; order not used here.
    return tuple(sorted({tuple(sorted(tuple(sorted(pair(x,y) for x,y in zip(r,r[1:]))) for r in rows)) for rows in layouts(n,records,h)}))

def sign(p,q):
    # sign of p*b+q, b^4=4/27, b>0. No float.
    if p==0:return (q>0)-(q<0)
    if q==0:return (p>0)-(p<0)
    if p*q>0:return (p>0)-(p<0)
    z=4*p**4-27*q**4
    return ((z>0)-(z<0))*((p>0)-(p<0))

@lru_cache(None)
def row_ok(adj):
    # For independent row set P and neighbor set Q, every column's
    # coefficient under +P,-Q is nonpositive, including loops.
    N=[0]*(1<<10)
    for P in range(1,1<<10):
        i=(P&-P).bit_length()-1;N[P]=N[P^(1<<i)]|adj[i]
        Q=N[P]
        if P&Q:continue
        w=sign((P&63).bit_count()-(Q&63).bit_count(),(P>>6).bit_count()-(Q>>6).bit_count())
        if w>0:return False
        if w==0 and any(Q>>i&1 and adj[i]&~P for i in range(10)):return False
    return True

@lru_cache(None)
def mate_ok(P,S):
    if any(len(r)==1 for r in S) is False:return False # A29.3
    # Full square sides must mate whole square sides of same color.
    w=Counter(r[0] for r in S if len(r)==1)
    if any(v%2 for v in w.values()):return False
    ts=[(i,c,len(r)==1) for i,r in enumerate(P+S) for c in r]
    if any(v%2 for v in Counter(c for i,c,f in ts).values()):return False
    def compatible(a,b):
        i,c,f=ts[a];j,d,g=ts[b]
        if c!=d:return False
        if f and i>=6 or g and j>=6:return f and g and i>=6 and j>=6
        if i<6 and j<6 and f!=g:return False
        return True
    mates=[set(j for j in range(len(ts)) if i!=j and compatible(i,j)) for i in range(len(ts))]
    adj=[0]*10
    def rec(left):
        if not left:return row_ok(tuple(adj))
        i=min(left,key=lambda k:len(mates[k]&left));a=ts[i][0]
        for j in mates[i]&left:
            b=ts[j][0];x,y=adj[a],adj[b]
            adj[a]|=1<<b;adj[b]|=1<<a
            ok=rec(left-{i,j});adj[a]=x;adj[b]=y
            if ok:return True
        return False
    return rec(set(range(len(ts))))

def main():
    n=6;_,cs=run(n);stats=Counter();rej=Counter();all_f0=0
    for part,rec,aa,bb in sorted(cs):
        a,b=totals(part,rec,aa,bb)
        if F(a)+F(b) or any(t==6 for t,s in part):continue
        if not accepts(n,part,rec):continue
        if n+split(a)>3*J(a) or n+a[0]+2*a[1]>9:continue
        if not check(n,part,rec,aa,bb,0):continue
        all_f0+=1
        P=row_sigs(n,side_record(part,rec,aa,0),3)
        S=row_sigs(4,side_record(part,rec,bb,1),2)
        if any(mate_ok(p,s) for p in P for s in S):stats[part]+=1
        else:rej[part]+=1
    assert all_f0==128
    print('B8_HEX_FLAT_FREE',all_f0,'retained',sum(stats.values()),'rejected',sum(rej.values()))
    for p in sorted(stats.keys()|rej.keys()):print(p,'pass',stats[p],'reject',rej[p])
    print('row signature cache',row_sigs.cache_info());print('pair cache',mate_ok.cache_info());print('row cut cache',row_ok.cache_info())
if __name__=='__main__':main()
