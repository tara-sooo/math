"""Independent audit of the nine whole Jordan pieces in layout 7201 with E omitted.
Use the proposed exact motions and convex subdivisions as input only. Every label
is reconstructed by an independent oriented edge-incidence complex (r.rings);
orthogonality, bidirectional covers, and the structure of the gap are checked.
"""
from pathlib import Path
import sys
root=Path(sys.argv[1]).resolve() if len(sys.argv)>1 else Path(__file__).resolve().parent.parent
sys.argv=[sys.argv[0],str(root)]
sys.path[:0]=[str(root/'constructive-recut'),str(root/'orbit')]
import audit_7201_corridor as R, audit_positive_geometry as A, nine_packing as N
H=N.P
def clean(r):
    p=list(r)
    while True:
        j=next((i for i in range(len(p)) if A.orient(p[i-1],p[i],p[(i+1)%len(p)])==0),None)
        if j is None:return tuple(p)
        del p[j]
def rdata(m):
    v,u,f=m.v,m.u,m.f
    a=(u[0],-f*u[1]);b=(u[1],f*u[0])
    assert A.sn(A.dot(a,a)-1)==A.sn(A.dot(b,b)-1)==A.sn(A.dot(a,b))==0
    assert abs(A.sn(A.cross(a,b)))==1
    return lambda z:(A.dot(a,z)+v[0],A.dot(b,z)+v[1])
def rings(ps):return [[clean(p) for p in c] for c in R.rings(ps)]
def area(ps):return sum((A.algebraic_area2(A.simple_ccw(q))/2 for q in ps),H.ZERO)
def dump_rings(out):
    return [(len(q[0]), len(q)-1,round(float(sum((A.algebraic_area2(p)/2 for p in q),H.ZERO)),12)) for q in out]
def check_state(X,G,rs,rt,stage):
    P,D=A.regular(H.pent,5),A.regular(H.D,12)
    assert A.sn(A.algebraic_area2(P)-A.algebraic_area2(D))==0 and not A.sn(A.algebraic_area2(P)-6)
    spp=[];dpp=[]
    for k,xs in sorted(X.items()):
        ys=rings(xs)
        assert len(ys)==len(ys[0])==1
        p=A.simple_ccw(ys[0][0]);assert A.sn(A.algebraic_area2(p)/2-area(xs))==0
        g=rdata(G[k]);q=A.simple_ccw(tuple(g(z)for z in p));assert A.sn(A.algebraic_area2(q)-A.algebraic_area2(p))==0
        spp.append(p);dpp.append(q)
    assert len(spp)==len(dpp)==9
    a,b=rings(rs),rings(rt)
    for r in (a,b):
        for c in r:
            assert len(c)==1 and A.sn(A.algebraic_area2(c[0]))>0
    ag=[c[0] for c in a];bg=[c[0] for c in b]
    A.covers(P,spp+ag);A.covers(D,dpp+bg)
    assert area(ag)==area(bg) and area(ag)==area(rs) and area(bg)==area(rt)
    # Independent support/positive interior overlap test using all exact convex
    # atoms, separate from winding (the generator uses winding itself).
    for parent,ps in ((P,[p for xx in X.values() for p in xx]+rs),
                      (D,[H.poly(tuple(rdata(G[k])(z) for z in p)) for k,xx in X.items() for p in xx]+rt)):
        assert all(area([H.inter(H.poly(p),H.poly(parent))])==area([p]) for p in ps)
        assert all(not H.inter(p,q) for j,p in enumerate(ps) for q in ps[:j])
    print(stage,'gap',float(area(ag)),'source',dump_rings(a),'target',dump_rings(b),'nine piece boundary sizes',[len(p) for p in spp],flush=True)
    return ag,bg
def solve():
    s,t,G,X,rs,rt=N.initial();base=area(rs)
    refs=[(0,'C','free',(None,None)),(1,'C','any',(5798255,-4896794)),(0,'C','free',(21521409,538003))]
    for stage,op in enumerate([None]+refs):
        if op is not None:X,rs,rt=N.apply(G,X,rs,rt,*op)
        ag,bg=check_state(X,G,rs,rt,stage)
    assert 7953237*H.ONE<10**7*(base-area(rs))/base<7953238*H.ONE
    assert 11101053*H.ONE<10**8*area(rs)<11101054*H.ONE
    print('gap areas agree as unordered component multisets?',sorted(area([p])for p in ag)==sorted(area([p])for p in bg),flush=True)
    free_hits={}
    for k,m in sorted(G.items()):
        hits=[q for x in rs for y in rt if(q:=H.inter(H.poly(x),m.inv().image(y)))]
        free_hits[k]=hits
    for k,ps in free_hits.items():
        if ps:print('static gap-to-gap move',k,len(ps),float(area(ps)),flush=True)
    print('labels with positive direct moves',''.join(k for k,p in free_hits.items() if p) or '(none)',flush=True)
    # Even after permuting names or taking intrinsic symmetries, can any
    # portion be added without removing material in either parent? Rigid maps
    # from whole placed polygon to another are determined by any directed edge.
    from poses import matches
    S={k:A.simple_ccw(rings(ps)[0][0])for k,ps in X.items()}
    T={k:A.simple_ccw(tuple(rdata(G[k])(z)for z in p))for k,p in S.items()}
    allposes=[]
    for k,p in sorted(S.items()):
        for j,q in sorted(T.items()):
            if len(p)!=len(q) or area([p])!=area([q]):continue
            for tup in matches(p,q):
                m=H.Motion(*tup);allposes.append((k,j))
                assert all(not H.inter(x,m.inv().image(y)) for x in rs for y in rt)
    assert len(allposes)==10 and all(i==j for i,j in allposes) and allposes.count(('B','B'))==2
    print('all 10 matches of whole placed polygons (including B symmetry, no alternate labels): zero positive gap-to-gap area',flush=True)
    return G,X,rs,rt,ag,bg,free_hits
if __name__=='__main__':solve()
