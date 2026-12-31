"""Exact packing of NINE whole Jordan polygons on both sides, WITH A GAP.
Layout 7201: remove old E, enlarge C, and allow neutral changes before taking
more free material.  This is not a nine-piece dissection.
"""
import sys
from pathlib import Path
here=Path(__file__).resolve().parent; saved=sys.argv[:];sys.argv=[sys.argv[0],str(here.parent)]
import return_exact as R
sys.argv=saved
import check_positive_patches as P
from audit_positive_geometry import covers,regular,algebraic_area2,simple_ccw
from collections import defaultdict
def clipall(a,b):return [z for p in a for q in b if (z:=P.inter(p,q))]
def erase(a,b):
    for p in b:a=P.remove(a,p)
    return a
def adj(a,b):
    for x,y in P.edges(a):
        e=P.sub(y,x);n=P.dot(e,e)
        for u,v in P.edges(b):
            if P.det(e,P.sub(u,x)) or P.det(e,P.sub(v,x)):continue
            j=P.dot(e,P.sub(u,x));k=P.dot(e,P.sub(v,x))
            if max(P.ZERO,min(j,k))<min(n,max(j,k)):return True
    return False
def groups(ps):
    unused=set(range(len(ps)));out=[]
    while unused:
        q=[unused.pop()];ns=q[:]
        while q:
            i=q.pop();ne={j for j in unused if adj(ps[i],ps[j])};unused-=ne
            q.extend(ne);ns.extend(ne)
        out.append([ps[i]for i in ns])
    return out
def one(ps):
    # Convex atoms are handled independently; common oriented boundary segments
    # cancel. Certify one simple CCW ring with no holes or isolated point contact.
    pts=list(dict.fromkeys(t for p in ps for t in p));net=defaultdict(int)
    for p in ps:
        for x,y in P.edges(p):
            t=P.sub(y,x);n=P.dot(t,t);row=[]
            for j,v in enumerate(pts):
                w=P.sub(v,x);z=P.dot(t,w)
                if not P.det(t,w) and z.sign()>=0 and (n-z).sign()>=0:row.append((z,j))
            row.sort()
            for (a,i),(b,j) in zip(row,row[1:]):net[min(i,j),max(i,j)]+=1 if i<j else -1
    assert all(abs(v)<=1 for v in net.values())
    es=[(i,j) if k>0 else (j,i) for(i,j),k in net.items() if k];D=dict(es)
    assert len(D)==len(es)==len(set(D.values())) and set(D)==set(D.values()) and D
    n=x=next(iter(D));r=[]
    while x in D:r.append(pts[x]);x=D.pop(x)
    assert x==n and not D and P.twice(tuple(r))>0
    r=simple_ccw(r)
    assert P.twice(r)/2==P.area(ps)
    return r
def center(ps):
    a=P.area(ps);tot=[P.ZERO,P.ZERO]
    for p in ps:
        for x,y in P.edges(p):
            d=P.det(x,y)
            for j in (0,1):tot[j]+=(x[j]+y[j])*d
    return tuple(v/(6*a) for v in tot)
def pick(ps,x0,y0): 
    if x0 is None:
        assert len(ps)==1;return ps[0]
    # Exact rational inequalities choose among the connected components.
    vv=[]
    for group in ps:
        x,y=center(group)
        if -3*P.ONE<10**7*x-x0<3*P.ONE and -3*P.ONE<10**7*y-y0<3*P.ONE:vv.append(group)
    assert len(vv)==1
    return vv[0]
def initial():
    s,t,g,inv=R.setup('7201','0040000000')
    G={i:P.Motion(*r)for i,r in g.items() if i!='E'}
    X={i:[P.poly(s[i])]for i in G}
    return s,t,G,X,[P.poly(s['E'])],[P.poly(t['E'])]
def apply(G,X,rs,rt,side,i,where,probe):
    if side:
        A={j:[G[j].image(p) for p in ps] for j,ps in X.items()};ra,rb=rt,rs; M={j:g.inv() for j,g in G.items()};par=P.poly(P.pent)
    else:
        A=X;ra,rb=rs,rt;M=G;par=P.poly(P.D)
    B={j:[M[j].image(p) for p in ps]for j,ps in A.items()}
    m=M[i];iv=m.inv()
    v=rb if where=='free' else ([par] if where=='any' else B[where])
    components=groups(clipall(ra,[iv.image(p)for p in v]))
    p=pick(components,*probe);q=[m.image(z) for z in p]
    A={j:ps[:]for j,ps in A.items()};ra=erase(ra,p);rb=erase(rb,q)
    for j in B:
        if j==i:assert not clipall(B[j],q);continue
        conflict=clipall(q,B[j]);shift=[M[j].inv().image(z) for z in conflict]
        A[j]=erase(A[j],shift);ra.extend(shift)
    A[i]+=p
    if side:return {j:[G[j].inv().image(z)for z in ps]for j,ps in A.items()},rb,ra
    return A,ra,rb
def validate(G,X,rs,rt):
    sr={j:one(ps)for j,ps in X.items()};assert len(sr)==9
    ds={}
    for j,p in sr.items():
        g=G[j];assert P.dot(g.u,g.u)==P.ONE and abs(g.f)==1
        ds[j]=simple_ccw(tuple(g.apply(z)for z in p))
    covers(regular(P.pent,5),list(sr.values())+rs)
    covers(regular(P.D,12),list(ds.values())+rt)
    assert P.area(rs)==P.area(rt)>0
    return sr,ds
def run():
    s,t,G,X,rs,rt=initial();base=P.area(rs)
    X,rs,rt=apply(G,X,rs,rt,0,'C','free',(None,None))
    validate(G,X,rs,rt);print('one source-target absorption: remaining %.12f'%float(P.area(rs)),flush=True)
    X,rs,rt=apply(G,X,rs,rt,1,'C','any',(5798255,-4896794))
    X,rs,rt=apply(G,X,rs,rt,0,'C','free',(21521409,538003))
    sr,ds=validate(G,X,rs,rt)
    ratio=(base-P.area(rs))/base
    assert 7953*P.ONE<10000*ratio<7954*P.ONE
    print('nine complete Jordan pieces on both sides; missing area %.12f; strictly between 79.53 and 79.54 percent of E assigned'%float(P.area(rs)))
    print('Not a dissection: gaps are still positive-area.')
    return sr,ds,rs,rt
def draw(pack,loc):
    sr,ds,rs,rt=pack;colors={'A':'#d88e75','B':'#6c9fb6','C':'#dcb266','D':'#6a9290','F':'#87b694','G':'#c88a9f','H':'#decaa0','I':'#9290bc','J':'#8eacc7'}
    out=['<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 900 480"><defs><pattern id="gap" width="7" height="7" patternUnits="userSpaceOnUse" patternTransform="rotate(40)"><rect width="7" height="7" fill="#f8d4d6"/><path d="M0 0V7" stroke="#b5284a" stroke-width="3"/></pattern></defs><rect width="900" height="480" fill="#fbfaf6"/>',
         '<g font-family="DejaVu Sans,sans-serif" fill="#233546"><text x="28" y="36" font-size="23" font-weight="700">Nine whole pieces, with an uncovered gap</text><text x="28" y="66" font-size="15">After three updates in layout 7201, every color is a single Jordan polygon on each side.</text></g>']
    for k,(parent,ps,free) in enumerate([(P.pent,sr,rs),(P.D,ds,rt)]):
      xx=[float(x) for x,y in parent];yy=[float(y)for x,y in parent];cx=(min(xx)+max(xx))/2;cy=(min(yy)+max(yy))/2
      def pts(poly):return ' '.join(f'{215+455*k+145*(float(x)-cx):.4f},{262-145*(float(y)-cy):.4f}'for x,y in poly)
      out.append(f'<polygon fill="url(#gap)" stroke="none" points="{pts(parent)}"/>')
      for i,p in ps.items():out.append(f'<polygon fill="{colors[i]}" stroke="#354e59" stroke-width="1.2" stroke-linejoin="round" points="{pts(p)}"/>')
      out.append(f'<polygon fill="none" stroke="#1c3140" stroke-width="1.8" points="{pts(parent)}"/>')
    out.append('<rect x="35" y="437" width="23" height="19" fill="url(#gap)"/><text x="69" y="452" font-family="DejaVu Sans,sans-serif" font-size="15" fill="#243444">Still uncovered in each parent: area 0.111010530755 (parent area 3). Not a dissection.</text></svg>')
    Path(loc).write_text('\n'.join(out)+'\n')
if __name__=='__main__':
    p=run()
    if '--svg' in sys.argv:draw(p,sys.argv[sys.argv.index('--svg')+1])


