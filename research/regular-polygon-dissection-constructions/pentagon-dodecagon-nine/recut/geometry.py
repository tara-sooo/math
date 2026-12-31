"""Generate exact source and target polygons for the ten-piece PT examples."""
import sys
from pathlib import Path
from itertools import product,combinations
from functools import lru_cache
from collections import Counter,defaultdict
from field import K,ONE,ZERO,s,t,u,r2,r3,r5,q,embeddings
sys.path.insert(0,str(Path(__file__).resolve().parent.parent))
from strips import all_strips
from count import pairs as outer_candidates

P=r2
d=(r2*r3-r2)/2
h=t/2
k=s*(5+r5)/4
A=s*(r5-1)/8
U,V=s/2-A,s/2+A
CAP=((-V,-h),(U,-h),(V,h))
BASE=((U,-h),(k+A,-h),(k-A,h),(V,h))
MID=(k+s/2)/2
cos36=(1+r5)/4
sin36=q*cos36
pent=(BASE[0],(MID,-h-s*sin36),*BASE[1:])
a,b,c=d/2,(1+r3)*d/2,(2+r3)*d/2
D=((-a,-c),(a,-c),(b,-b),(c,-a),(c,a),(b,b),
   (a,c),(-a,c),(-b,b),(-c,a),(-c,-a),(-b,-b))
H=(r3*a,a)
targets=(D[5:9],(D[4],D[5],H),D[:5]+(H,),(D[5],*D[8:],D[0]))
period,rows=next(all_strips())


def sub(z,w):return z[0]-w[0],z[1]-w[1]
def add(z,w):return z[0]+w[0],z[1]+w[1]
def times(r,z):return r*z[0],r*z[1]
def det(z,w):return z[0]*w[1]-z[1]*w[0]
def dot(z,w):return z[0]*w[0]+z[1]*w[1]
def edges(p):return zip(p,p[1:]+p[:1])
def twice(p):return sum((det(x,y) for x,y in edges(p)),ZERO)
def ccw(p):return p if twice(p)>0 else p[::-1]


def clip(p,window):
    for x,y in edges(ccw(window)):
        e=sub(y,x)
        result=[]
        for v,w in edges(p):
            z=det(e,sub(v,x))
            zz=det(e,sub(w,x))
            if z.sign()>=0:result.append(v)
            if z.sign()*zz.sign()<0:
                result.append(add(v,times(z/(z-zz),sub(w,v))))
        p=tuple(result)
        if len(p)<3:return ()
    return p if twice(p) else ()


def align(p,v):
    e=sub(p[1],p[0])
    n=dot(e,e)
    for i,z in enumerate(v):
        for step in (1,-1):
            w=sub(v[(i+step)%len(v)],z)
            if dot(w,w)!=n:continue
            for rev in (1,-1):
                def fit(x,z=z,w=w,rev=rev):
                    t0=sub(x,p[0])
                    return add(z,add(times(dot(e,t0)/n,w),
                                     times(rev*det(e,t0)/n,(-w[1],w[0]))))
                if all(fit(x)==v[(i+step*j)%len(v)] for j,x in enumerate(p)):
                    return fit
    raise ArithmeticError('placement')


def swap(z):
    x,y=z
    return (-u*x+t/P*y,t/P*x+u*y)


@lru_cache(None)
def red(name,sign,j):
    return tuple(swap((sign*x+2*k*j,sign*y)) for x,y in (BASE if name=='B' else CAP))


@lru_cache(None)
def blue(row,label):
    tile=next(tile for tile in rows[row] if tile.label==label)
    p=tuple(tuple((v.a+v.b*r3)*d/2 for v in z) for z in tile.points)
    return p,align(p,targets[label])


def phase(i,key):
    if isinstance(key,int):return ONE/key
    if len(key)==2:return ONE*key[0]/key[1]
    name,sign,j,label,m,vertex,side=key
    p=red(name,sign,j)
    e=sub(p[(side+1)%len(p)],p[side])
    return det(e,sub(blue(i,label)[0][vertex],p[side]))/(e[1]*P)-m


CASES={4:[('C',-1,0,0,0,0,0),5,('B',1,0,0,-2,1,0)],
       6:[('B',1,0,0,-1,3,2)],
       7:[('B',-1,1,2,-2,3,1),(3,4),('C',1,0,0,-2,0,1)]}


def cells(i,tau):
    out=[]
    for key,_,_ in outer_candidates(period,rows[i],-1):
        name,sign,j,label,m=key
        shift=((m+tau)*P,ZERO)
        v,fit=blue(i,label)
        p=clip(red(name,sign,j),tuple(add(x,shift) for x in v))
        if not p:continue
        a=tuple(times(sign,sub(swap(x),(2*k*j,ZERO))) for x in p)
        if name=='C':
            a=tuple((MID+cos36*x+sin36*y,-h-sin36*x+cos36*y) for x,y in a)
        b=tuple(fit(sub(x,shift)) for x in p)
        assert twice(ccw(a))==twice(ccw(b))
        out.append((key,ccw(a),ccw(b)))
    assert len(out)==10
    assert sum((twice(a) for key,a,b in out),ZERO)==6*ONE
    return sorted(out,key=lambda t:(t[0][0],t[0][1]*(1 if t[0][0]=='B' else -1),t[0][3:]))


def variants(data,back,flip):
    aa,bb=[],[]
    for (name,sign,j,label,m),a,b in data:
        if flip and name=='C':
            a=tuple((2*MID-x,y) for x,y in a[::-1])
        if back and label in (1,2):
            b=tuple(((x-r3*y)/2,(-r3*x-y)/2) for x,y in b[::-1])
        aa.append(a)
        bb.append(b)
    return aa,bb


if __name__=='__main__':
    for i,keys in CASES.items():
        for key in keys:
            tau=phase(i,key)
            result=cells(i,tau)
            print(i,float(tau),[round(float(twice(a))/2,5) for _,a,b in result],flush=True)
