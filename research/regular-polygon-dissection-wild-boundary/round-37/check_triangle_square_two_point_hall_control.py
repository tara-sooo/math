"""Exact two-point Hall control for an equilateral triangle and a square.
Python 3 standard library. The ordered field is Q[h], h^4=3, h>0."""
from fractions import Fraction as F
from functools import lru_cache,reduce
from math import gcd,lcm,isqrt
from itertools import combinations,product

def add(a,b):return tuple(x+y for x,y in zip(a,b))
def neg(a):return tuple(-x for x in a)
def sub(a,b):return add(a,neg(b))
def mul(a,b):
    v=[0]*4
    for i,x in enumerate(a):
        if x:
            for j,y in enumerate(b):
                if y:
                    k=i+j;v[k%4]+=(3 if k>=4 else 1)*x*y
    return tuple(v)
def rat(x,y=1):return (F(x,y),0,0,0)
Z=rat(0);O=rat(1);h=(0,1,0,0);r=(0,0,0,F(1,3));sqrt3=(0,0,1,0)
assert mul(h,r)==O and mul(sqrt3,sqrt3)==rat(3)
@lru_cache(None)
def interval(d):
    n=isqrt(isqrt(3*d**4));assert n**4<3*d**4<(n+1)**4
    return n,n+1
@lru_cache(None)
def sgn(a):
    if not any(a):return 0
    d=1<<28
    while True:
        lo,hi=interval(d)
        lower=sum(x*(lo if x>0 else hi)**j*d**(3-j) for j,x in enumerate(a))
        upper=sum(x*(hi if x>0 else lo)**j*d**(3-j) for j,x in enumerate(a))
        if lower>0:return 1
        if upper<0:return -1
        d*=d   # Since X^4-3 is irreducible, a nonzero cubic cannot vanish.
def dot(a,b):return reduce(add,(mul(x,y) for x,y in zip(a,b)),Z)
def vp(a,b):return [add(x,y) for x,y in zip(a,b)]
def vn(a):return [neg(x) for x in a]
def det(a,b,c,d):return sub(mul(a,d),mul(b,c))
def Tm(A):return tuple(zip(*A))
def mv(A,p):return tuple(dot(z,p) for z in A)
def mm(A,B):return tuple(mv(Tm(B),row) for row in A)
def comp(F,G):
    A,t=F;B,u=G;return mm(A,B),vp(mv(A,u),t)
def inverse(F):
    A,t=F;B=Tm(A);return B,vn(mv(B,t))
def pt(F,p):A,t=F;return vp(mv(A,p),t)
ID=(((O,Z),(Z,O)),(Z,Z))
def R(c,s,e):
    return ((c,mul(rat(-e),s)),(s,mul(rat(e),c)))
def rc(a,b,e):return R(rat(b*b-a*a,a*a+b*b),rat(2*a*b,a*a+b*b),e)
V=((Z,h),(neg(r),Z),(r,Z))
Y=((O,rat(39,40)),(rat(1,10),rat(1,40)),(rat(39,40),rat(1,40)))
U=(R(mul(rat(-1,2),sqrt3),rat(1,2),-1),rc(7,20,1),rc(-11,20,-1))
Fwd=tuple((M,vp(y,vn(mv(M,v)))) for M,y,v in zip(U,Y,V))
Back=tuple(inverse(g) for g in Fwd)
# Geometric signed guards need only be positive multiples of the unit normals.
HOST=(((Z,O,Z),(neg(sqrt3),neg(O),h),(sqrt3,neg(O),h)),
      ((O,Z,Z),(neg(O),Z,O),(Z,O,Z),(Z,neg(O),O)))
def guards(tag,g):
    A,t=g
    return [tuple(mv(Tm(A),v[:2]))+(add(v[2],dot(v[:2],t)),) for v in HOST[tag]]
def vector_eq(f,g):
    A,t=f;B,u=g
    e=[tuple(sub(z,w) for z,w in zip(v,q))+(sub(s,u0),) for v,q,s,u0 in zip(A,B,t,u)]
    return e+[tuple(neg(z) for z in row) for row in e]
def outside(tag,g):return [[tuple(neg(z) for z in row)] for row in guards(tag,g)]
def introw(row):
    D=lcm(*(F(x).denominator for a in row for x in a))
    row=tuple(tuple(int(x*D) for x in a) for a in row)
    g=reduce(gcd,(abs(x) for a in row for x in a)) or 1
    return tuple(tuple(x//g for x in a) for a in row)
def vertex_table(rows):
    ans=set()
    for (a,b,c),(d,e,f) in combinations(rows,2):
        w=det(a,b,d,e);sw=sgn(w)
        if not sw:continue
        x=det(b,c,e,f);y=det(c,a,f,d)
        weak=pos=0
        for j,(l,m,n) in enumerate(rows):
            z=sw*sgn(add(add(mul(l,x),mul(m,y)),mul(n,w)))
            if z>=0:weak|=1<<j
            if z>0:pos|=1<<j
        ans.add((weak,pos))
    return tuple(ans)
def systems(base,opts,strictbase=(),verbose=False):
    rows=[];ix={}
    def mask(gu):
        z=0
        for rr in gu:
            p=introw(rr)
            if p not in ix:ix[p]=len(rows);rows.append(p)
            z|=1<<ix[p]
        return z
    b=mask(base);sb=mask(strictbase)
    opts=[[mask(s) for s in choices] for choices in opts]
    vs=vertex_table(rows);hits=count=0
    for ids in product(*opts):
        req=reduce(int.__or__,ids,sb); needed=req|b
        got=0;anypoint=False
        for w,p in vs:
            if w&needed==needed:anypoint=True;got|=p
        if anypoint and req&got==req:hits+=1
        count+=1
    return count,hits
def audits():
    totals=[0,0,0,0]
    for tag in range(2):
        to=(Fwd,Back)[tag];back=(Back,Fwd)[tag]
        out=lambda g:outside(1-tag,g)
        n,k=systems(guards(tag,ID),[out(g) for g in to])
        print('missing',tag,n,k);totals[0]+=k
        for i,j in combinations(range(3),2):
            l=3-i-j
            # y lies in tag, x_i=to_i(y), x_j=to_j(y) live in opposite tag.
            b=guards(tag,ID)+guards(1-tag,to[i])+guards(1-tag,to[j])
            bad=lambda a,m:outside(tag,comp(back[m],to[a]))
            cross=[bad(i,j),bad(j,i)]
            for special in (None,i,j):
                bb=b;op=cross.copy()
                if special is None:op+= [bad(i,l),bad(j,l)]
                else:
                    bb=bb+vector_eq(to[l],to[special])
                    op.append(bad(j if special==i else i,l))
                n,k=systems(bb,op)
                # If a closed-point witness exists, test true interior versions separately.
                kk=systems(bb,op,strictbase=b)[1] if k else 0
                print('pair',tag,i,j,special,n,k,kk);totals[1 if special is None else 2]+=k;totals[3]+=kk
    print('TOTAL violation patterns',totals);assert totals==[0,0,0,0]

def slack(tag,p):
    raw=[add(dot(v[:2],p),v[2]) for v in HOST[tag]]
    if tag==0:return [raw[0],mul(rat(1,2),raw[1]),mul(rat(1,2),raw[2])]
    return raw
def in_ball(tag,p,rho):
    assert all(sgn(sub(z,rho))>0 for z in slack(tag,p))
def out_ball(tag,p,rho):
    assert any(sgn(add(z,rho))<0 for z in slack(tag,p))
def disjoint(p,q,rho):
    d=vp(p,vn(q));return sgn(sub(dot(d,d),mul(rat(4),mul(rho,rho))))>0
def mix(a,b,k):
    return tuple(add(x,mul(k,sub(y,x))) for x,y in zip(a,b))
def inside(tag,p,strict=False):assert all(sgn(z)>=(1 if strict else 0) for z in slack(tag,p))
SQ=((Z,Z),(O,Z),(O,O),(Z,O))
def extras():
    rho=rat(1,20);root=(rat(47,100),rat(24,100))
    sa,sb=pt(Back[2],root),pt(Back[0],root)
    A,B=pt(Fwd[1],sa),pt(Fwd[1],sb)
    for p in (root,A,B):in_ball(1,p,rho)
    for p in (sa,sb):in_ball(0,p,rho)
    for p,q in combinations((root,A,B),2):assert disjoint(p,q,rho)
    assert disjoint(sa,sb,rho)
    out_ball(0,pt(Back[1],root),rho)
    for p in (A,B):
        for j in (0,2):out_ball(0,pt(Back[j],p),rho)
    # Every root/point disk can use only its named target(s).
    print('explicit reverse 3-to-2, radius 1/20: passed')
    # Three source switches and three target switches, including the tangent
    # apex and the exact corner-forward physical-prefix length as a MASK only.
    for j,k in enumerate((rat(3,5),rat(1,2),rat(3,10))):
        p=mix(V[j],V[(j+1)%3],k)
        for i in (j,(j+1)%3):inside(1,pt(Fwd[i],p))
        inside(1,pt(Fwd[j],V[j]))
    switches=(mix(SQ[0],SQ[1],rat(1,5)),Y[0],mix(SQ[3],SQ[0],rat(3,20)))
    lists=((switches[0],SQ[1],switches[1]),(switches[1],SQ[2],SQ[3],switches[2]),(switches[2],SQ[0],switches[0]))
    for i,lis in enumerate(lists):
        for p in lis:inside(0,pt(Back[i],p))
    # Each label has a genuinely geometrically exclusive square corner.
    for j,c in enumerate((SQ[1],SQ[2],SQ[0])):
        for i in range(3):
            if i!=j:out_ball(0,pt(Back[i],c),Z)
    # Its image and inverse triple of closed geometric masks have actual open balls.
    for j in range(3):
        inside(1,pt(Fwd[j],(Z,rat(3,10))),True)
        inside(0,pt(Back[j],(rat(1,3),rat(1,3))),True)
    print('cyclic closed mask arcs, 3 geometric exclusive corners, both geometric triple interiors: passed')
    # Relative group includes a nonzero translation (square of actual affine
    # reverser) and an irrational direct rotation. Conjugating yields a dense
    # translation subgroup in the full plane.
    H=comp(Back[0],Fwd[1]);AA,t=comp(H,H)
    assert AA==ID[0] and any(sgn(z) for z in t)
    print('nonzero relative glide-square: passed')
if __name__=='__main__':audits();extras()
