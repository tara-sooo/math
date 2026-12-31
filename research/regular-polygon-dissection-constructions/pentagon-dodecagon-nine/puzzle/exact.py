"""Exact affine tile data and independent checks of incidence identities."""
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'recut'))
from geometry import *
from field import bounds,SCALE
from math import acos,pi,atan2
from collections import defaultdict
from functools import lru_cache

UNIT=10**14
SIX=10**6
FULL=60*SIX
BETA=round(acos(float(-u))*30/pi*SIX)

def mul(z,w):
    a,b=z;x,y=w
    return a*x-b*y,a*y+b*x

def conj(z):return z[0],-z[1]

step=mul((cos36,sin36),(r3/2,-ONE/2))
tilt=(-u,t/P)

def powers(z,n):
    a=[(ONE,ZERO)]
    for _ in range(n):
        a.append(mul(a[-1],z))
    return a

base=powers(step,60)
assert base[-1]==(ONE,ZERO)
slant=powers(tilt,28)
assert base[1][0]>0 and base[1][1]>0
dirs={}
exponent={}
for j in range(-28,29):
    for i in range(60):
        d=(SIX*i+BETA*j)%FULL
        assert d not in dirs
        v=mul(base[i],slant[j] if j>=0 else conj(slant[-j]))
        assert v[1].sign()==(0 if d in (0,FULL//2) else 1 if d<FULL//2 else -1)
        dirs[d]=v
        exponent[d]=j

def orientation(v):
    d=round(atan2(float(v[1]),float(v[0]))*FULL/(2*pi))
    for j in (0,1,-1):
        i=round((d-BETA*j)/SIX)
        h=(i*SIX+BETA*j)%FULL
        w=dirs[h]
        if not det(v,w) and dot(v,w)>0:return h
    raise AssertionError(v)

def enc(z):
    lo=sum(w*bounds[i][0 if w>0 else 1] for i,w in z[1])
    hi=sum(w*bounds[i][1 if w>0 else 0] for i,w in z[1])
    den=z[0]*SCALE
    k=(UNIT*lo+den//2)//den
    assert (k-1)*den<=UNIT*lo<=UNIT*hi<=(k+1)*den
    return k

def no_event(row,lo,hi,items):
    # A change of edge inventory requires a vertex to meet an edge.
    for (name,sign,j,label,m),_,_ in items:
        r=red(name,sign,j)
        v=blue(row,label)[0]
        for p,w,dg in ((r,v,1),(v,r,-1)):
            for x,y in edges(p):
                e=sub(y,x)
                for z in w:
                    if not e[1]:
                        assert det(e,sub(z,x))
                        continue
                    v0=det(e,sub(z,x))/e[1]
                    tau=v0*dg/P-m
                    if lo<tau<hi:
                        z0=add(z,(v0,ZERO))
                        assert dot(sub(z0,x),sub(z0,y))>0

def generate(case):
    row,index=divmod(case,10)
    keys=CASES[row]
    if index==1 and row!=6:
        a,b=phase(row,keys[0]),phase(row,keys[2])
        left=cells(row,(2*a+b)/3)
        right=cells(row,(a+2*b)/3)
        no_event(row,a,b,left)
    else:
        left=right=cells(row,phase(row,keys[index]))
    result=[]
    for (key,p,_),(other,z,_) in zip(left,right):
        assert key==other and len(p)==len(z)
        v=sub(p[1],p[0])
        j=next(i for i,(x,y) in enumerate(edges(z)) if
               not det(v,sub(y,x)) and dot(v,sub(y,x))>0)
        z=z[j:]+z[:j]
        result.append((p,z))
    return result+[(pent,pent),(D,D)]

def encode(case):
    lengths=[]
    polys=[]
    for p,q0 in generate(case):
        out=[]
        for (a,b),(x,y) in zip(edges(p),edges(q0)):
            z,w=sub(b,a),sub(y,x)
            h=orientation(z)
            assert orientation(w)==h
            m,n=dot(z,dirs[h]),dot(w,dirs[h])
            l,r=2*m-n,2*n-m
            assert l.sign()>=0 and r.sign()>=0 and l<3 and r<3
            key=(l,r)
            if key not in lengths:lengths.append(key)
            out.append((lengths.index(key),h))
        powers_used=[exponent[h] for _,h in out]
        assert max(powers_used)-min(powers_used)<=1
        if len(polys)>=10:assert all(k==0 for k in powers_used)
        polys.append(out)
    return lengths,polys

cases=[40,41,42,60,70,71,72]
def write():
    print(len(dirs))
    for d,v in dirs.items():print(d,*map(enc,v))
    for case in cases:
        ls,ps=encode(case)
        print(case,len(ls))
        for pair in ls:print(*map(enc,pair))
        for w in ps:print(len(w),*(x for p in w for x in p))

def verify(name):
    count=0
    cache={}
    @lru_cache(None)
    def proj(c,i,h):
        if c not in cache:cache[c]=encode(c)[0]
        return tuple(v*dirs[h][0] for v in cache[c][i])
    for line in open(name):
        c,*v=map(int,line.split())
        assert len(v)%3==0
        a=b=ZERO
        for i,h,f in zip(v[::3],v[1::3],v[2::3]):
            x,y=proj(c,i,h)
            a+=f*x;b+=f*y
        assert not a and not b,(count,line,float(a),float(b))
        count+=1
    print('exact identities checked',count)

if __name__=='__main__':
    if len(sys.argv)==1:write()
    else:verify(sys.argv[1])

