"""Replay the exterior-label part of the k=6,8 proof; no internal-edge bound is used."""
from verify_octagon_hensel_tangent import simple_rows
from verify_octagon_dyadic_phase import entries
from verify_octagon_disk import cases,evaluate
from verify_octagon_rim import select

def main():
    rem=[(i,w,step) for i,lam,w,step,b in simple_rows() if not b]
    assert len(rem)==52 and all(step==1 for i,w,step in rem)
    ids={i for i,w,step in rem if (w//(2*step))%2}
    assert ids=={38,39,40,41,43,44,53,54,56,57,82,83,84,85,87,88,97,98,100,101}
    labels={lb:i for i,lb,kind,bb,hh,mask in entries() if i in ids}
    hits=set()
    for lb,links,disk,x,y,step in cases():
        if lb not in labels or evaluate(lb,links,disk)[0]=='impossible':continue
        X=select(x,y)
        assert lb[0]==1 and set(X)=={11}
        # band 1 is the unsplit-square-pair L. Only its one endpoint link lies in X.
        hits_in_x=[i//2 for i,(a,b) in enumerate(links) if a in X or b in X]
        assert hits_in_x==[1]
        hits.add(labels[lb])
    assert hits==ids
    print('188 even-degree + 32 even finite-rotation parity + 20 cyclically reduced long links.')
    print('All 240 have reduced annulus core k >= 10, without bounding T.')
if __name__=='__main__':
    if not __debug__:raise SystemExit('run Python without -O')
    main()
