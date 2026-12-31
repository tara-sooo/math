"""Generate bounded integer coefficients for independently checkable area tests."""
from poses import *
from field import bounds, SCALE
from boundaries import arrangement, boundary

UNIT=10**15

def enc(z):
    a=sum(w*bounds[i][0 if w>0 else 1] for i,w in z[1])
    b=sum(w*bounds[i][1 if w>0 else 0] for i,w in z[1])
    den=z[0]*SCALE
    k=(UNIT*a+den//2)//den
    assert (k-1)*den<=UNIT*a<=UNIT*b<=(k+1)*den
    assert abs(k)<=5*UNIT
    return k

def inverse(v):
    (a,b),(x,y),s=v
    return ((-x*a-y*b,s*(y*a-x*b)),(x,-s*y),s)

def emit(p):
    print(len(p))
    for v,w in edges(p):
        e=sub(w,v)
        print(*map(enc,(*v,-e[1],e[0],-det(e,v))))

def components(ps,indices):
    net=arrangement(ps)
    count=boundary(*net,indices)[0]
    parts=[]
    remain=set(indices)
    while remain:
        current={min(remain)}
        for _ in indices:
            current.update([i for i in remain-current
                           if any(boundary(*net,(i,j))[0]==1 for j in current)])
        parts.append(sum(1<<j for j in current))
        remain-=current
    assert count==len(parts)
    return parts

def pack():
    emit(ccw(pent));emit(ccw(D))
    for tag,aa,bb,mm in instances():
        print(tag)
        for p,v,poses in zip(aa,bb,mm):
            emit(p);emit(v)
            print(len(poses))
            for motion in poses:
                for o,r,s in [motion,inverse(motion)]:
                    print(*map(enc,(*o,*r)),s)
        if tag in ('6000','6001'):
            assert components(aa,[1,2,7,8,9])==[6,896]

if __name__=='__main__':pack()
