#!/usr/bin/env python3
"""Pure integer verification of the two archived closed-grid Hall cuts."""
from fractions import Fraction as Fr
from pathlib import Path
from json import loads

def verify(c):
    D=c["grid"]
    assert type(D) is int and D>0
    assert Fr(1732051,10**6)**2>3
    assert 3*Fr(577350,10**6)**2<1 and 12*Fr(288675,10**6)**2<1
    assert (4*Fr(329019,10**6))**4>3
    e=(329019*D+999999)//1000000
    S=set()
    for x,u,v in c["source_column_runs"]:
        assert u<=v
        for y in range(u,v+1):
            assert (x,y) not in S and 1000000*y>=-288675*D
            assert 1732051*max(abs(x),abs(x+1))+1000000*(y+1)<=577350*D
            S.add((x,y))
    assert len(S)==c["source_count"]
    F=c["transforms"]
    assert len(F)==3
    N=set()
    for den,a,b,tx,ty,sgn in F:
        assert den>0 and a*a+b*b==den*den and sgn in (-1,1)
        for x,y in S:
            i=a*x-sgn*b*y+tx*D; j=b*x+sgn*a*y+ty*D
            xmin=max(-e,(i+min(a,0)+min(-sgn*b,0)-1)//den)
            xmax=min(e-1,(i+max(a,0)+max(-sgn*b,0))//den)
            ymin=max(-e,(j+min(b,0)+min(sgn*a,0)-1)//den)
            ymax=min(e-1,(j+max(b,0)+max(sgn*a,0))//den)
            N.update((u,v) for u in range(xmin,xmax+1) for v in range(ymin,ymax+1))
    assert len(N)==c["outer_neighbor_count"] and len(S)>len(N)
    gap=Fr(len(S)-len(N),D*D)
    assert gap==Fr(c["deficit"])
    print(c["name"],D,len(S),len(N),str(gap))
if __name__=="__main__":
    for x in loads(Path(__file__).with_name("grid_hall_cuts.json").read_text()):
        verify(x)
