#!/usr/bin/env python3
"""Compressed exact count of hex-square geometries, with symmetric-phase arithmetic pruning.
Usage: python count_refine.py R6.csv mask1.csv ... (old scale32 or new scale64)
"""
import csv,sys
from math import isqrt
from collections import defaultdict
B=64

def fourth(n):return isqrt(isqrt(n)) if n>=0 else 0

def load(path):
    rows=list(csv.DictReader(open(path)));den=int(rows[0]['den']);b=int(rows[0]['bin_scale']);assert B%b==0 and len(rows)==(b//2)*(3*b//4)
    assert len({(r['hex_bin'],r['square_bin']) for r in rows})==len(rows)
    k=B//b;ex=set()
    for r in rows:
        assert int(r['den'])==den and int(r['bin_scale'])==b
        if r['status']=='excluded':
            h,j=int(r['hex_bin']),int(r['square_bin'])
            ex.update((i,l) for i in range(h*k,(h+1)*k) for l in range(j*k,(j+1)*k))
    return den,ex

def runs(good):
    out=[]
    for j in good:
        if out and out[-1][1]==j:out[-1]=(out[-1][0],j+1)
        else:out.append((j,j+1))
    return out

def data(path):
    for row in csv.DictReader(open(path)):
        fam=row['family'];a,b,l,h,step=[int(row[k]) for k in ('first','den','second_min','second_max','step')]
        if fam=='triangle':continue
        if fam=='hex-vertex-up':yield fam,b*b,a*a,0,h,(3*a)%b==0,(3*a+8*b)**2,6*a*a
        elif fam=='hex-side-horizontal':yield fam,12,a*a,B//2-1,h,a%2==0,32*12,a*a
        elif fam=='hex-generic':
            J=a
            for Y in range(l,h+1,step):
                D=J*J+3*Y*Y
                i=min(B//2-1,isqrt(B*B*3*Y*Y//D))
                yield fam,9,D,i,fourth((D*D-1)//12),True,((J-3*Y+8)*(J+3*Y)*9)**2,54*D*D
        else:raise ValueError(fam)

if __name__=='__main__':
    filters=sorted([load(f) for f in sys.argv[2:]],key=lambda x:x[0]);cache={}
    for n in range(len(filters)+1):
        for i in range(B//2):
            mask=set(j for den,ex in filters[:n] for h,j in ex if h==i)
            cache[n,i]=runs(j for j in range(3*B//4) if j not in mask)
    stats=defaultdict(lambda:[0,0,0,0,0,0,0,0])
    for fam,P,Q,i,km,arith,bnum,bden in data(sys.argv[1]):
        v=stats[fam];v[0]+=1;v[1]+=km
        if not arith:continue
        v[2]+=1;v[3]+=km
        n=sum(P*den*den<=Q for den,_ in filters)
        A=27*Q*Q;D=4*P*P*B**4
        def less(a):return min(km,fourth((A*a*a-1)//D)) if a>0 else 0
        mid=less(B*B//2)
        def cnt(lo,hi):
            k=0
            for l,h in cache[n,i]:
                a=l*l;b=h*h
                k+=max(0,min(lo,less(b))-min(lo,less(a)))
                k+=max(0,max(hi,less(B*B-a))-max(hi,less(B*B-b)))
            return k
        k=cnt(mid,mid);v[4]+=(k>0);v[5]+=k
        if fam=='hex-side-horizontal' and P*140**2<=Q:continue
        lo=hi=mid
        if 2*bnum<bden:
            def prefix(a,b):
                if a<=0:return 0
                return min(km,fourth((27*Q*Q*a*a-1)//(4*P*P*b*b)))
            lo=min(mid,prefix(bnum,bden));hi=max(mid,prefix(bden-bnum,bden))
        k=cnt(lo,hi);v[6]+=(k>0);v[7]+=k
    for f,v in stats.items():print(f,*v)
    print('TOTAL',*(sum(v[j] for v in stats.values()) for j in range(8)))
