"""Effective boundary sector layouts after reflex transfer elimination."""
from itertools import combinations_with_replacement
import sys

def physical():
    for r,s in combinations_with_replacement((1,3,5,7),2):
        z=(0,r,s)
        sets=[{k%8 for k in range(0,16,2) if x<=k<=z[(i+1)%3]+(8 if i==2 else 0)} for i,x in enumerate(z)]
        if any(len(c)>2 or any((x+4)%8 in c for x in c) for c in sets):continue
        yield 'Y_%d_%d'%(r,s),tuple(sorted([(k,1) for k in (2,4,6)]+[(x,2) for x in z])),1
    # Opposite noncorner roots. Either label of the fork is equivalent by 180-degree rotation.
    yield 'fork',((0,1),(1,3),(2,1),(4,1),(5,2),(6,1)),1
    yield 'double_reflex',((0,1),(1,2),(2,1),(4,1),(5,2),(6,1)),2

def effective():
    for name,rec,n in physical():
        for vs in combinations_with_replacement(range(6),n):
            eff=tuple((pos,d+vs.count(i)) for i,(pos,d) in enumerate(rec))
            yield name+'_'+''.join(map(str,vs)),eff,rec

def encode(records):
    T=[(0,1,2,0),(1,3,6,0),(2,1,2,1),(3,2,6,1),(4,1,2,2),(5,2,6,2)]
    return T,[(pos,d,3 if pos%2==0 else 6,3+pos//2) for pos,d in records]

def key(rec):
    # only use rotations, no reflection: retain exact order of sectors.
    return min(tuple(sorted(((p+k)%8,d) for p,d in rec)) for k in (0,2,4,6))

if __name__=='__main__':
    es=list(effective());groups={}
    for name,e,r in es:groups.setdefault(key(e),[]).append(name)
    if len(sys.argv)==1:
        for i,(k,v) in enumerate(groups.items()):print(i,k,','.join(v))
        print('total',len(es),'unique',len(groups))
    else:
        i=int(sys.argv[1]);rec=list(groups)[i];t,s=encode(rec)
        print('core'+str(i),6,6)
        for _,d,a,row in t+s:print(d,a,row)
