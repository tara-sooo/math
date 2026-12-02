"""Square layouts for B4: F=0, I_T=I_S=0, T boundary fork. Standard library."""
from itertools import combinations_with_replacement
import sys

def layouts():
    # rotation puts sole split corner at position 0; open side positions 1,3,5,7.
    for rs in combinations_with_replacement((1,3,5,7),2):
        roots=(0,)+rs
        for fork in range(3):
            sets=[set() for _ in roots]
            for i,x in enumerate(roots):
                y=roots[(i+1)%3]+(8 if i==2 else 0)
                sets[i].update(k%8 for k in range(0,16,2) if x<=k<=y)
            if fork==0: sets[1].add(0) # arc between two other roots
            if any(len(s)>2 or any((x+4)%8 in s for x in s) for s in sets for x in s):continue
            # distinct repeated root positions kept; vertices labelled by occurrence.
            records=[(k,1) for k in (2,4,6)]
            records+= [(x,3 if i==fork else 2) for i,x in enumerate(roots)]
            records.sort(key=lambda z:z[0]) # stable, two roots on same side
            yield f'fork_{rs[0]}_{rs[1]}_{fork}',records
    # Two double noncorner roots on opposite sides (else one owner contains opposite corners).
    yield 'lens',[(0,1),(1,3),(2,1),(4,1),(5,3),(6,1)]

def encode(records):
    # (cyclic position, sector count, angle sum in pi/6, exterior side row)
    T=[(0,1,2,0),(1,3,6,0),(2,1,2,1),(3,2,6,1),(4,1,2,2),(5,2,6,2)]
    S=[(pos,d,3 if pos%2==0 else 6,3+pos//2) for pos,d in records]
    return T,S
if __name__=='__main__':
    ls=list(layouts())
    if len(sys.argv)==1:
        for name,r in ls:print(name,r)
    else:
        for name,r in ls:
            if name!=sys.argv[1]:continue
            t,s=encode(r)
            print(name,len(t),len(s))
            for _,d,a,row in t+s:print(d,a,row)
            break
        else:raise ValueError(sys.argv[1])
