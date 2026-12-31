"""Locate the exact ten-cell phase sets for the three attaining short rows."""
from exact import *
def interval(row,key):
    name,sign,j,label,m=key
    a=red(name,sign,j)
    b=tuple(add(v,(P*m,ZERO)) for v in blue(row,label)[0])
    lo,hi=-ONE,2*ONE
    for pts in [a,b]:
        for x,y in edges(pts):
            e=sub(y,x)
            l=[det(e,z) for z in a]
            r=[det(e,z) for z in b]
            for u0,speed in [(max(l)-min(r),e[1]*P),(max(r)-min(l),-e[1]*P)]:
                if speed>0:lo=max(lo,-u0/speed)
                elif speed<0:hi=min(hi,-u0/speed)
                elif u0.sign()<=0:return None
    return (lo,hi) if lo<hi else None

def check():
    for i,keys in CASES.items():
        a,b=phase(i,keys[0]),phase(i,keys[-1])
        pool={key:interval(i,key) for key,_,_ in outer_candidates(period,rows[i],-1)}
        pool={k:v for k,v in pool.items() if v}
        ts=sorted({a,b,ZERO,ONE}|{x for pair in pool.values() for x in pair if ZERO<x<ONE})
        active=None
        for x in ts+[(x+y)/2 for x,y in zip(ts,ts[1:])]:
            now={k for k,(l,r) in pool.items() if l<x<r}
            if x<a or b<x:assert len(now)>10
            else:
                assert len(now)==10
                if active is None:active=now
                assert active==now
        print('row',i,'ten-cell phases',float(a),float(b),file=sys.stderr)
if __name__=='__main__':check()
