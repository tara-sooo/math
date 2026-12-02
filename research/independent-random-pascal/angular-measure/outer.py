"""Finite outer LP of the angular hierarchy (fixed rational p,s).
All interval endpoints and candidate verification use Fraction.
"""
from fractions import Fraction as F
from itertools import product
from functools import lru_cache
from verify import power,Q
import argparse,json

def compositions(n,r):
    if r==1:
        yield (n,);return
    for i in range(n+1):
        for z in compositions(n-i,r-1):yield (i,*z)

def cells(r,n):
    for total in range(max(0,n-r),n+1):
        for j in compositions(total,r):
            if max(j)>=n:continue
            a=[F(i,n) for i in j];b=[F(i+1,n) for i in j]
            yield tuple((max(a[i],1-sum(b)+b[i]),min(b[i],1-sum(a)+a[i])) for i in range(r))

def add(x,y):return x[0]+y[0],x[1]+y[1]
def neg(x):return -x[1],-x[0]
def scale(x,t):return x[0]*t,x[1]*t

def out(a,b,plus):
    if plus:return a[0]+b[0],min(F(1),a[1]+b[1])
    return max(F(0),a[0]-b[1],b[0]-a[1]),max(a[1]-b[0],b[1]-a[0])

@lru_cache(maxsize=200000)
def test(box,m,s):
    v=[(F(power(a,s)[0],Q),F(power(b,s)[1],Q)) for a,b in box]
    D=(sum(a for a,b in v),sum(b for a,b in v));d=sum(m)
    if d==0:return D
    if d==1:return v[m.index(1)]
    if D[1]==0:return F(0),F(0)
    l=u=F(1)
    for (a,b),e in zip(v,m):l*=a**e;u*=b**e
    return l/D[1]**(d-1),min(D[1],u/D[0]**(d-1)) if D[0] else D[1]

def constraints(r,degree):
    for k in range(1,r):
        ms=[(1,)] if k==1 else [m for d in range(1,degree+1) for m in compositions(d,k)]
        for m in ms:
            for i in range(r-k):
                yield ('S',i,m)
                yield ('T',i,m)

def residual(box,con,p,s):
    kind,i,m=con;k=len(m);a=test(box[i:i+k],m,s)
    if kind=='S':return add(test(box[i+1:i+k+1],m,s),neg(a))
    v=(F(0),F(0))
    for coin in product([0,1],repeat=k):
        y=tuple(out(box[i+j],box[i+j+1],b) for j,b in enumerate(coin));w=p**sum(coin)*(1-p)**(k-sum(coin))
        v=add(v,scale(test(y,m,s),w))
    return add(v,neg(a))

def matrix(r,n,degree,p,s):
    if not (r>=2 and n>=1 and degree>=1 and 0<=p<=1 and s>0):raise ValueError('invalid hierarchy parameters')
    cs=list(constraints(r,degree));bs=list(cells(r,n))
    rows=[]
    for b in bs:
        rr=[residual(b,c,p,s) for c in cs]
        rows.append([a for a,z in rr]+[-z for a,z in rr])
    return cs,rows

def check(r,n,degree,p,s,coeff):
    cs,rows=matrix(r,n,degree,p,s);c=list(map(F,coeff))
    if len(c)!=2*len(cs) or any(x<0 for x in c):raise ValueError('bad coefficient')
    margin=min(sum(x*y for x,y in zip(c,row)) for row in rows)
    if margin<=0:raise ValueError('not a certificate')
    return margin

def search(r,n,degree,p,s):
    import numpy as np
    from scipy.optimize import linprog
    cs,rows=matrix(r,n,degree,p,s);a=np.array(rows,float);k=a.shape[1]
    res=linprog([0]*k+[-1],A_ub=np.column_stack([-a,np.ones(len(a))]),b_ub=np.zeros(len(a)),A_eq=[[1]*k+[0]],b_eq=[1],bounds=[(0,None)]*k+[(None,None)],method='highs')
    if not res.success:raise RuntimeError(res.message)
    print('cells',len(rows),'constraints',len(cs),'candidate margin',res.x[-1])
    c=[str(round(float(x),8)) for x in res.x[:-1]]
    try:
        margin=check(r,n,degree,p,s,c)
        print('PASS',margin);return dict(r=r,n=n,degree=degree,p=str(p),s=str(s),coeff=c,margin=str(margin))
    except ValueError:
        print('No verified outer-LP separation');return None

if __name__=='__main__':
    ap=argparse.ArgumentParser();ap.add_argument('--r',type=int,default=2);ap.add_argument('--n',type=int,default=20);ap.add_argument('--degree',type=int,default=2);ap.add_argument('--p',default='4/5');ap.add_argument('--s',default='1');ap.add_argument('--check');ap.add_argument('--save');a=ap.parse_args()
    if a.check:
        c=json.load(open(a.check));print('PASS',check(c['r'],c['n'],c['degree'],F(c['p']),F(c['s']),c['coeff']))
    else:
        c=search(a.r,a.n,a.degree,F(a.p),F(a.s))
        if c and a.save:json.dump(c,open(a.save,'w'),indent=2)
