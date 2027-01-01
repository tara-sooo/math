"""Dual-number tangent obstruction: only 240 exterior endpoint labels, no internal search."""
from functools import reduce
from operator import xor
from collections import Counter
from verify_octagon_disk import cases,evaluate
from verify_octagon_pairings import matrices
from verify_octagon_two_flats import turn
from verify_octagon_dyadic_phase import entries

def simple_rows():
    data={lb:(links,x,step) for lb,links,disk,x,y,step in cases()
          if evaluate(lb,links,disk)[0]!='impossible'}
    for idx,lb,kind,bb,hh,mask in entries():
        if mask:continue
        links,rim,step=data[lb]
        j,f,g=lb[:3]
        # With octagon side=1, square side=0, zeta=1, over F2: octagon
        # vertices alternate, all square corners coincide, both flats lie one
        # unit away. First crossing has zero translation (we align it).
        pos=[j0%2 for j0 in range(8)]+[f]*4+[f^1]*2
        ops=matrices(lb);u=next(r for d,r in ops if d<0)
        cols=[(((r-u*(d<0))//step)%2,int(d<0)) for d,r in ops]
        tv=[pos[a]^pos[b] for a,b in links[::2]]
        assert tv==[pos[a]^pos[b] for a,b in links[1::2]] and tv[2]==0
        A=[(l,n) for l in (0,1) for n in (0,1)
           if all((l*a)^(n*b)==v for (a,b),v in zip(cols,tv))]
        assert len(A)==1
        lam=A[0][0];w=turn(rim);assert w in (2,4) and w%(2*step)==0
        yield idx,lam,w,step,lam*((w//(2*step))%2)

def main():
    rows=list(simple_rows());bad=[i for i,l,w,s,h in rows if h]
    # Independent fixed IDs of the rank-2 tangent computation.
    expected=[1,2,4,8,9,11,13,14,62,63,67,69,70,72,74,75,106,107,110,111,
              112,113,114,120,122,123,126,127,128,129,134,135,136,139,140,
              141,142,143,146,147,148,149,151,153,154,156,160,161,185,189,219,223]
    assert len(rows)==104 and bad==expected
    print('lambda, turn, visible-step:',sorted(Counter((l,w,s) for i,l,w,s,h in rows).items()))
    print('New tangent exclusions:',len(bad),bad)
    print('For these and the original 136: even [E:L].')
if __name__=='__main__':
    if not __debug__:raise SystemExit('run Python without -O')
    main()
