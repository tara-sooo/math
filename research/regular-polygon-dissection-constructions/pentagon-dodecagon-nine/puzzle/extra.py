"""Numerical screen of extra cuts through one PT tile."""
from pathlib import Path
import sys,itertools
sys.path.insert(0,str(Path(__file__).resolve().parent.parent))
from draw import *
from collections import Counter

def polyline(p):
    if area(p)<0:p=p[::-1]
    return str(len(p))+' '+' '.join(f'{z.real:.17g} {z.imag:.17g}' for z in p)

def read(f):
    n,*v=map(float,next(f).split())
    return [complex(a,b) for a,b in zip(v[::2],v[1::2])]

def split(p,x,y):
    e=y-x
    if abs(e)<1e-8:return None
    e/=abs(e)
    a=[];b=[]
    for u,v in zip(p,p[1:]+p[:1]):
        t=(e.conjugate()*(u-x)).imag
        r=(e.conjugate()*(v-x)).imag
        if t>=-1e-9:a.append(u)
        if t<=1e-9:b.append(u)
        if min(t,r)<-1e-9 and max(t,r)>1e-9:
            z=u+(v-u)*t/(t-r)
            a.append(z);b.append(z)
    if min(abs(area(a)),abs(area(b)))<1e-8:return None
    return a,b

def dist(p):
    return tuple(sorted(round(abs(x-y),8) for x,y in itertools.combinations(p,2)))

def added(ps):
    # All diagonals. Also extend each edge line of a tile into
    # an immediate neighbor meeting that edge at a T-junction.
    for k,p in enumerate(ps):
        for i,j in itertools.combinations(range(len(p)),2):
            if j-i in (1,len(p)-1):continue
            yield k,p[i],p[j],'diag'
        for l,q in enumerate(ps):
            if k==l:continue
            for x,y in zip(q,q[1:]+q[:1]):
                for v,w in zip(p,p[1:]+p[:1]):
                    for z in (x,y):
                        if abs(abs(z-v)+abs(z-w)-abs(v-w))<1e-10:
                            yield k,x,y,'extend'

def layouts():
    with open(sys.argv[1]) as f:
        for w in f:
            row,id,n=map(int,w.split())
            a,b=read(f),read(f);ps=[read(f) for _ in range(n)]
            yield row,id,a,b,ps

seen=set()
t=Counter()
num=0
for row,id,a,b,ps in layouts():
 for k,x,y,method in added(ps):
    both=split(ps[k],x,y)
    if not both:continue
    w=ps[:k]+ps[k+1:]+list(both)
    key=tuple(sorted(dist(o) for o in w))
    if key in seen:continue
    seen.add(key)
    num+=1
    t[method]+=1
    print(row*10+id,num,len(w))
    print(polyline(a));print(polyline(b))
    for z in w:print(polyline(z))
    print(num,row,id,k,method,x,y,file=sys.stderr)
print(t,file=sys.stderr)
