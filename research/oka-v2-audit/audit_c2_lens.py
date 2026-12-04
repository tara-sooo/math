#!/usr/bin/env python3
"""Independent validation of the continuous b52 lens certificate (report 28 §4.3.3).
Checks archived interval trees with exact homogeneous rational polygon clipping,
not the author's Fourier–Motzkin/one-variable elimination. No upstream code run.
Only the point-set terminal is checked, not the 48-key physical point transfer.
"""
import hashlib, io, json, sys, zipfile, urllib.request, urllib.parse
from pathlib import Path
from math import gcd, isqrt

URL="https://zenodo.org/records/24826794/files/"+urllib.parse.quote("第28報（第2版）：再計算用付属資料.zip")+"?download=1"
MD5="dfb4dad57bbad7f1853acb43873437ab"
ENTRY="sources/results/support_general_reflection_b52_dual_cover_audit_20261204_1111.json"
D=100_000_000
G=1_000_000
def ceil(n,d):return -((-n)//d)
def iv(n):return (n*D,n*D)
Z=iv(0);ONE=iv(1);TWO=iv(2)
H=(isqrt(3*D*D),isqrt(3*D*D)+1)
A=(isqrt(isqrt(3*D**4)),isqrt(isqrt(3*D**4))+1)
assert H[0]**2<3*D**2<H[1]**2 and A[0]**4<3*D**4<A[1]**4

def add(x,y):return x[0]+y[0],x[1]+y[1]
def neg(x):return -x[1],-x[0]
def sub(x,y):return add(x,neg(y))
def half(x):return x[0]//2,ceil(x[1],2)
def mul(x,y):
    v=[a*b for a in x for b in y]
    return min(v)//D,ceil(max(v),D)
def plus(p,q):return tuple(add(x,y) for x,y in zip(p,q))
def minus(p,q):return tuple(sub(x,y) for x,y in zip(p,q))
def dot(p,q):return add(mul(p[0],q[0]),mul(p[1],q[1]))
def points(x):
    y=sub(A,x);aa=half(A);hh=half(H)
    O=(Z,Z);B=(TWO,Z);C=(ONE,H)
    r=(ONE,Z);s=(add(ONE,aa),mul(H,sub(ONE,aa)));t=(aa,mul(H,aa))
    R=plus(r,(mul(hh,y),half(y)))
    S=plus(s,(neg(mul(hh,y)),neg(half(y))))
    T=plus(t,(mul(hh,x),neg(half(x))))
    u=(A,y);v=(Z,x);U=(sub(A,half(ONE)),add(y,hh));V=(sub(TWO,A),x)
    return ((O,r,t,R,T),(B,r,s,R,S),(C,s,t,S,T)),((O,(A,Z),u,v,U,V),((A,A),(Z,A),u,v,U,V))
def trig(l,r,quadrant):
    # Exact rational endpoint evaluation on [0,1], in original certificate units G.
    c=lambda t:(G*G-t*t,G*G+t*t)
    s=lambda t:(2*G*t,G*G+t*t)
    lo=lambda f,t:f(t)[0]*D//f(t)[1]
    hi=lambda f,t:ceil(f(t)[0]*D,f(t)[1])
    C=(lo(c,r),hi(c,l));S=(lo(s,l),hi(s,r))
    for _ in range(quadrant):C,S=neg(S),C
    return C,S
def normalize(p):
    x,y,z=p
    if z<0:x,y,z=-x,-y,-z
    g=gcd(gcd(abs(x),abs(y)),z)
    assert z>0
    return x//g,y//g,z//g
def clip(poly,row):
    """Intersect closed rational polygon with ax+by+c>=0, including boundary equality."""
    if not poly:return []
    a,b,c=row
    val=lambda p:a*p[0]+b*p[1]+c*p[2]
    out=[]
    p=poly[-1];v=val(p)
    for q in poly:
        w=val(q)
        if (v>=0)!=(w>=0):
            out.append(normalize(tuple(v*y-w*x for x,y in zip(p,q))))
        if w>=0:out.append(q)
        p,v=q,w
    return out

def excludes(P,Q,l,r,quadrant,det):
    C,S=trig(l,r,quadrant)
    def rot(p):
        x,y=p
        if det<0:y=neg(y)
        return sub(mul(C,x),mul(S,y)),add(mul(S,x),mul(C,y))
    p0=P[0]
    # w=g(p0) is in the square. All interval coefficient signs are
    # relaxed outward using w>=0. w itself has real coordinates, not a grid.
    xl=yl=0;xh=yh=A[1]
    for p in P:
        x,y=rot(minus(p,p0))
        xl=max(xl,-x[1]);yl=max(yl,-y[1])
        xh=min(xh,A[1]-x[0]);yh=min(yh,A[1]-y[0])
    if xl>xh or yl>yh:return True
    poly=[normalize((x,y,D)) for x,y in ((xl,yl),(xh,yl),(xh,yh),(xl,yh))]
    for q in Q:
        for n,b in (((Z,ONE),Z),((H,neg(ONE)),Z),((neg(H),neg(ONE)),mul(TWO,H))):
            rn=rot(n)
            c=add(add(b,dot(n,p0)),dot(rn,q))
            poly=clip(poly,(-rn[0][0],-rn[1][0],c[1]))
            if not poly:return True
    return False

def audit(raw):
    assert hashlib.md5(raw).hexdigest()==MD5
    with zipfile.ZipFile(io.BytesIO(raw)) as z:cert=json.loads(z.read(ENTRY))
    cover=cert["cover"];assert len(cover)==128
    total=closed=unknown=assignments=0;per_bin=[]
    prev=None
    for j,rec in enumerate(cover):
        l,r=int(rec["l"]),int(rec["r"]);assert rec["j"]==j and 0<=l<r and (prev is None or l<=prev)
        if j==0:assert 2*l*D<=H[0]*G
        prev=r
        P,Q=points((l*D//G,ceil(r*D,G)))
        verified=[]
        for k,roots in enumerate(rec["covers"]):
            if roots is None:
                verified.append(False);unknown+=1;continue
            assert len(roots)==8
            for idx,tree in enumerate(roots):
                pos=0
                def visit(lo,hi,depth):
                    nonlocal pos,total
                    assert pos<len(tree)
                    ch=tree[pos];pos+=1
                    if ch=="0":
                        assert excludes(P[k//2],Q[k%2],lo,hi,idx//2,(-1,1)[idx%2]),(j,k,idx,lo,hi)
                        total+=1;return
                    assert ch=="1" and depth<9 and hi-lo>1
                    mid=(lo+hi)//2
                    visit(lo,mid,depth+1);visit(mid,hi,depth+1)
                visit(0,G,0);assert pos==len(tree)
            verified.append(True);closed+=1
        assert len(verified)==6
        for u in range(3):
            for v in range(3):
                if u==v:continue
                assert verified[2*u] or verified[2*v+1],(j,u,v)
                assignments+=1
        per_bin.append({"bin":j,"closed_pairs":sum(verified)})
    assert prev*D>=A[1]*G
    return {"scope":"b52 necessary point-set continuous exclusion only; archived trees checked by independent exact polygon clipping; physical transfer pending",
            "archive_md5":MD5,"interval_scale":D,"bins":len(cover),"closed_pairs":closed,"unknown_individual_pairs":unknown,"closed_leaves":total,
            "excluded_distinct_owner_assignments":assignments,"per_bin":per_bin}

if __name__=="__main__":
    raw=Path(sys.argv[1]).read_bytes() if len(sys.argv)>1 else urllib.request.urlopen(URL,timeout=45).read()
    print(json.dumps(audit(raw),ensure_ascii=False,indent=2))
