from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'recut'))
from geometry import *

def matches(p,v):
    e=sub(p[1],p[0])
    n=dot(e,e)
    for i,z in enumerate(v):
        for step in (1,-1):
            w=sub(v[(i+step)%len(v)],z)
            if dot(w,w)!=n:continue
            def fit(t0,z=z,w=w,step=step):
                x=sub(t0,p[0])
                return add(z,add(times(dot(e,x)/n,w),
                             times(step*det(e,x)/n,(-w[1],w[0]))))
            if all(fit(x)==v[(i+step*j)%len(v)] for j,x in enumerate(p)):
                o=fit((ZERO,ZERO))
                yield o,sub(fit((ONE,ZERO)),o),step

def instances():
    for row,keys in CASES.items():
        for j,key in enumerate(keys):
            data=cells(row,phase(row,key))
            for back,flip in product(range(2),repeat=2):
                aa,bb=variants(data,back,flip)
                maps=[list(matches(x,y)) for x,y in zip(aa,bb)]
                assert all(maps)
                yield f'{row}{j}{back}{flip}',aa,bb,maps

def generate():
    def emit(p):
        print(len(p),*(float(x) for z in p for x in z))
    emit(ccw(pent));emit(ccw(D))
    for tag,aa,bb,mm in instances():
        print(tag)
        for p,v,poses in zip(aa,bb,mm):
            emit(p);emit(v)
            print(len(poses),*(w for o,r,s in poses for w in (*map(float,o),*map(float,r),s)))

if __name__=='__main__':generate()
