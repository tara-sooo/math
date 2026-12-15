#!/usr/bin/env python3
"""Count compressed Round06 hex geometry records surviving certified angular bins.
No enumeration of k; all k ranges counted by exact fourth-root thresholds.
Usage: python count_hex.py ../round-06/vertical_candidates.csv hex_filter.csv hex_support_500.csv hex_support_1000.csv
"""
import csv,sys
from math import isqrt
from collections import defaultdict
B=32

def fourth(n):return isqrt(isqrt(n)) if n>=0 else 0

def load(path):
    with open(path) as f: rows=list(csv.DictReader(f))
    assert len(rows)==(B//2)*(3*B//4)
    den=int(rows[0]['den'])
    ex=set()
    for r in rows:
        assert int(r['den'])==den and int(r['bin_scale'])==B
        if r['status']=='excluded':ex.add((int(r['hex_bin']),int(r['square_bin'])))
    return den,ex

def runs(good):
    out=[]
    for j in good:
        if out and out[-1][1]==j:out[-1]=(out[-1][0],j+1)
        else:out.append((j,j+1))
    return out

def count(P,Q,i,km,filters):
    # d^2=P/Q; R=(kd/s)^2=2P k^2/(3 sqrt(3) Q), irrational.
    # R< a/b iff 4 P^2 b^2 k^4 < 27 Q^2 a^2.
    mask=set()
    for den,ex in filters:
        if P*den*den<=Q: mask.update(j for h,j in ex if h==i)
    if not mask:return km
    A=27*Q*Q;D=4*P*P*B**4
    def less(a): return min(km,fourth((A*a*a-1)//D)) if a>0 else 0
    # min(R,1-R) angle bins; split at R=1/2 to avoid overlap.
    mid=less(B*B//2);total=0
    for l,h in runs(j for j in range(3*B//4) if j not in mask):
        a=l*l;b=h*h
        total+=max(0,min(mid,less(b))-min(mid,less(a)))
        total+=max(0,max(mid,less(B*B-a))-max(mid,less(B*B-b)))
    return total

def data(path):
    with open(path) as f:
        for row in csv.DictReader(f):
            fam=row['family'];a,b,l,h,step=[int(row[k]) for k in ('first','den','second_min','second_max','step')]
            if fam=='triangle':continue
            if fam=='hex-vertex-up':yield fam,b*b,a*a,0,h
            elif fam=='hex-side-horizontal':yield fam,12,a*a,B//2-1,h
            elif fam=='hex-generic':
                J=a
                for Y in range(l,h+1,step):
                    D=J*J+3*Y*Y
                    i=min(B//2-1,isqrt(B*B*3*Y*Y//D))
                    yield fam,9,D,i,fourth((D*D-1)//12)
            else:raise ValueError(fam)

if __name__=='__main__':
    filters=[load(f) for f in sys.argv[2:]]
    # precompute union masks for each threshold interval & hex bin
    filters.sort()
    cache={}
    for n in range(len(filters)+1):
        for i in range(B//2):
            mask=set(j for den,ex in filters[:n] for h,j in ex if h==i)
            cache[n,i]=[(l,h) for l,h in runs(j for j in range(3*B//4) if j not in mask)]
    stats=defaultdict(lambda:[0,0,0,0])
    for fam,P,Q,i,km in data(sys.argv[1]):
        n=sum(P*den*den<=Q for den,_ in filters)
        if n==0:k=km
        else:
            A=27*Q*Q;D=4*P*P*B**4
            def less(a):return min(km,fourth((A*a*a-1)//D)) if a>0 else 0
            mid=less(B*B//2);k=0
            for l,h in cache[n,i]:
                a=l*l;b=h*h
                k+=max(0,min(mid,less(b))-min(mid,less(a)))
                k+=max(0,max(mid,less(B*B-a))-max(mid,less(B*B-b)))
        v=stats[fam];v[0]+=1;v[1]+=km;v[2]+=(k>0);v[3]+=k
    for f,v in stats.items():print(f,*v)
    print('TOTAL',*(sum(v[j] for v in stats.values()) for j in range(4)))
