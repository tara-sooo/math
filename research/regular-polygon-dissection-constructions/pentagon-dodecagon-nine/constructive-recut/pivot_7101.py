"""Four rigorously replayable, piece-count-preserving exchanges in layout 7101.
No Shapely, numerical fitting, or reference drawing needed. This is a different
ten-piece starting geometry, NOT a nine-piece dissection.
"""
from pathlib import Path
import sys,json
here=Path(__file__).resolve().parent
sys.path.insert(0,str(here.parent/'orbit'))
from poses import *
from boundaries import arrangement
from check_positive_patches import Motion
from audit_positive_geometry import simple_ccw,certify_regular
from collections import Counter
def canon(q):
    p=list(simple_ccw(q))
    while True:
        k=next((j for j,z in enumerate(p) if not det(sub(z,p[j-1]),sub(p[(j+1)%len(p)],z))),None)
        if k is None:break
        del p[k]
    j=min(range(len(p)),key=lambda j:p[j])
    return tuple(p[j:]+p[:j])
def image(f,p):return canon(tuple(f.apply(z) for z in p))
def join(p,q,subtract=False):
    vs,fs=arrangement([p,q]);net=Counter()
    for ring,sg in zip(fs,[1,-1 if subtract else 1]):
        for a,b in edges(ring):
            net[min(a,b),max(a,b)]+=sg*(1 if a<b else -1)
    ds=[(a,b) if v>0 else (b,a) for (a,b),v in net.items() if v]
    assert all(abs(v)<=1 for v in net.values())
    d=dict(ds); assert len(d)==len(ds)==len(set(d.values())) and set(d)==set(d.values()) and d
    head=j=next(iter(d));pout=[]
    while j in d:
        pout.append(vs[j]);j=d.pop(j)
    assert j==head and not d and twice(tuple(pout))>0
    r=canon(pout)
    assert twice(r)==twice(p)+(-1 if subtract else 1)*twice(q)
    return r
def maps(p,q):
    return [Motion(*m) for m in matches(p,q)]
def move(pair,i,j,k,side,gi,hi):
    l=[p[side] for p in pair];r=[p[1-side] for p in pair]
    f=maps(l[i],r[i])[gi];h=maps(l[k],r[k])[hi]
    # l[j] is attached to l[i]. Its f-image is excised from r[k]; the
    # h-inverse excision in l[k] supplies the new l[j] at the previous count.
    w=image(f,l[j]);v=image(h.inv(),w)
    l[i]=join(l[i],l[j]);r[i]=image(f,l[i])
    r[k]=join(r[k],w,True);l[k]=join(l[k],v,True);l[j]=v
    return list(zip(r,l) if side else zip(l,r))
def verify(pairs):
    mo=[];pp=[]
    for p,q in pairs:
        m=maps(p,q)[0];assert set(image(m,p))==set(q)
        x,y=m.u;sg=m.f;mo.append((((x,-sg*y),(y,sg*x)),m.v));pp.append(p)
    certify_regular(pent,D,pp,mo,wanted=10)
def print_svg(st,loc):
    colors=['#dd9879','#6ba6bd','#e6b655','#3d7c82','#9477a3','#78ae80','#d18eac','#e2d292','#8487b6','#8cacf4']
    out=['<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 890 450"><rect width="890" height="450" fill="#faf9f4"/><g font-family="DejaVu Sans,sans-serif" fill="#183449"><text x="30" y="37" font-weight="700" font-size="22">A different pair of ten-piece layouts</text><text x="30" y="68" font-size="15">7101, after four exact exchanges. The matching colors are congruent; the count is still ten.</text></g>']
    for n,parent in enumerate((pent,D)):
        xx=[float(x) for x,y in parent];yy=[float(y) for x,y in parent];cx=(min(xx)+max(xx))/2;cy=(min(yy)+max(yy))/2
        for i,p in enumerate(st):
            coords=' '.join(f'{222+444*n+145*(float(x)-cx):.4f},{255-145*(float(y)-cy):.4f}'for x,y in p[n])
            out.append(f'<polygon fill="{colors[i]}" stroke="#28404a" stroke-width="1.1" stroke-linejoin="round" points="{coords}"/>')
    out+=['</svg>'];Path(loc).write_text('\n'.join(out)+'\n')
def run():
    row,j,back,flip=7,1,0,1;aa,bb=variants(cells(row,phase(row,CASES[row][j])),back,flip)
    p=[(canon(s),canon(t)) for s,t in zip(aa,bb)];verify(p)
    actions=[(4,0,5,0),(5,0,1,1),(2,7,4,1),(2,0,4,1)]
    for z,((i,j,k,side),(gi,hi)) in enumerate(zip(actions,CHOICES),1):
        p=move(p,i,j,k,side,gi,hi);verify(p)
        print('stage',z,': ten simple Jordan pieces, exact isometries, both oriented boundaries verified')
    if '--svg' in sys.argv:print_svg(p,sys.argv[sys.argv.index('--svg')+1])
    return p
CHOICES=[(0,0),(0,0),(3,0),(0,0)]
if __name__=='__main__':run()

