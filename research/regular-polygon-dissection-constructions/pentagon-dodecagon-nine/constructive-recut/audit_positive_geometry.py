"""Independent exact positive-witness checker for a polygonal dissection.
Pass the two CCW parents, list of source polygons, and (2x2 matrix, offset)
for each piece.  Ring orientation may be arbitrary.  Inputs must be exact
(rationals or an ordered field); never binary floats. No tolerance is used.
"""
from collections import Counter
from fractions import Fraction
def fail(msg): raise ValueError(msg)
def check(v,msg): 
    if not v: fail(msg)
def sn(x):
    if type(x) is int or isinstance(x,Fraction): return int(x>0)-int(x<0)
    if callable(getattr(x,'sign',None)):return x.sign()
    raise TypeError('need exact ordered field or Fraction/int, not '+type(x).__name__)
def diff(b,a):return b[0]-a[0],b[1]-a[1]
def cross(u,v):return u[0]*v[1]-u[1]*v[0]
def dot(u,v):return u[0]*v[0]+u[1]*v[1]
def orient(a,b,c):return sn(cross(diff(b,a),diff(c,a)))
def edges(p):return zip(p,p[1:]+p[:1])
def on(a,b,x):return orient(a,b,x)==0 and sn(dot(diff(x,a),diff(x,b)))<=0
def overlap(a,b,c,d):
    o=orient(a,b,c),orient(a,b,d),orient(c,d,a),orient(c,d,b)
    return o[0]*o[1]<0 and o[2]*o[3]<0 or any(on(u,v,w) for u,v,w in [(a,b,c),(a,b,d),(c,d,a),(c,d,b)])
def simple_ccw(ring):
    p=tuple(map(tuple,ring))
    for a,b in p:sn(a);sn(b)
    check(len(p)>=3 and len(set(p))==len(p),'missing or repeated vertices')
    e=list(edges(p))
    for i,(a,b) in enumerate(e):
        # Adjacent edges may make a straight continuation, not a hairpin.
        c=p[(i+2)%len(p)]
        check(orient(a,b,c)!=0 or sn(dot(diff(b,a),diff(c,b)))>0,'adjacent edges overlap')
        for j,(c,d) in enumerate(e[i+2:],i+2):
            if i==0 and j==len(p)-1:continue
            check(not overlap(a,b,c,d),'self-crossing or non-adjacent contact')
    signed=sn(sum(cross(a,b) for a,b in e))
    check(signed,'polygon has zero signed area')
    return p if signed>0 else p[::-1]
def covers(parent,parts):
    rings=[simple_ccw(parent)]+[simple_ccw(p) for p in parts]
    pts=list(dict.fromkeys(p for r in rings for p in r))
    z=Counter()
    for i,ring in enumerate(rings):
        for a,b in edges(ring):
            v=diff(b,a)
            x=sorted((dot(diff(c,a),v),k) for k,c in enumerate(pts) if on(a,b,c))
            check(pts[x[0][1]]==a and pts[x[-1][1]]==b,'sorting in field')
            s=-1 if i==0 else 1
            for (_,j),(_,k) in zip(x,x[1:]):
                z[min(j,k),max(j,k)]+=s if j<k else -s
    check(not any(z.values()),'piece boundaries do not add to parent boundary')
def algebraic_area2(p):return sum(cross(a,b) for a,b in edges(p))
def regular(parent,n):
    p=simple_ccw(parent)
    check(len(p)==n,'wrong number of regular-parent sides')
    es=tuple(diff(b,a) for a,b in edges(p))
    turns=[(dot(a,b),cross(a,b)) for a,b in edges(es)]
    r=dot(es[0],es[0]);c,s=turns[0]
    check(sn(r)>0 and sn(s)>0,'not convex CCW')
    for e,(u,v) in zip(es,turns):
        check(sn(dot(e,e)-r)==sn(u-c)==sn(v-s)==0,'sides or successive turns unequal')
    return p
def certify_regular(P,Q,source,maps,wanted=9):
    P,Q=regular(P,5),regular(Q,12)
    check(sn(algebraic_area2(P)-algebraic_area2(Q))==0,'unequal parent areas')
    return certify(P,Q,source,maps,wanted)
def certify(P,Q,source,maps,wanted=9):
    check(len(source)==len(maps)==wanted,'wrong number of source pieces or maps')
    target=[]
    for p,(mat,trans) in zip(source,maps):
        (a,b),(c,d)=mat; x,y=map(tuple,mat)
        for v in (*x,*y,*trans):sn(v)
        check(sn(dot(x,x)-1)==sn(dot(y,y)-1)==sn(dot(x,y))==0,'matrix not orthogonal')
        check(abs(sn(a*d-b*c))==1,'singular matrix')
        target.append(tuple((a*u+b*v+trans[0],c*u+d*v+trans[1]) for u,v in p))
    covers(P,source);covers(Q,target)
    return target
