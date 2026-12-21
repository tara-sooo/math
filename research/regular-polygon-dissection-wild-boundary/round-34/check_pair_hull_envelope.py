"""An exact convex-envelope calibration, not a dissection or Hall certificate.
Requires Python 3 and SymPy. No floating-point geometric decision is made.
Adjoining theta=2**(1/4)+sqrt(3) gives a real field containing every input.
"""
from functools import cmp_to_key, lru_cache
from math import isqrt
from fractions import Fraction
from sympy import QQ, sqrt, root

K = QQ.algebraic_field(root(2,4),sqrt(3))
Z,O=K.zero,K.one
def rat(n,d=1): return K.convert(QQ(n,d))
a,b=K.from_sympy(root(2,4)),K.from_sympy(sqrt(3))
assert K.ext.as_expr()==root(2,4)+sqrt(3)
@lru_cache(maxsize=None)
def sgn(e):
    if not e:return 0
    cs=[Fraction(int(c.numerator),int(c.denominator)) for c in e.to_list()]
    for bits in (48,96,192,384,768,1536):
        B=1<<bits
        # floor(B*2^(1/4)) and floor(B*sqrt(3)), no approximate roots
        n=isqrt(isqrt(2*B**4))+isqrt(3*B**2)
        lo,hi=Fraction(n,B),Fraction(n+2,B)
        L=H=Fraction()
        for c in cs:
            prod=L*lo,L*hi,H*lo,H*hi
            L,H=min(prod)+c,max(prod)+c
        if L>0:return 1
        if H<0:return -1
    raise ArithmeticError("precision unresolved")
def add(x,y):return (x[0]+y[0],x[1]+y[1])
def sub(x,y):return (x[0]-y[0],x[1]-y[1])
def dot(x,y):return x[0]*y[0]+x[1]*y[1]
def det(x,y):return x[0]*y[1]-x[1]*y[0]
def mul(v,k):return v[0]*k,v[1]*k
def rot(p,c,s):return c*p[0]-s*p[1],s*p[0]+c*p[1]
def edges(P):return list(zip(P,P[1:]+P[:1]))
def normals(P):
    return [(q[1]-p[1],p[0]-q[0]) for p,q in edges(P) if p!=q]
def lines(P):return [(u,dot(u,p)) for (p,q) in edges(P) if p!=q for u in [(q[1]-p[1],p[0]-q[0])]]
def convpoly(n,rad,c,s):
    p=(rad,Z); ans=[]
    for j in range(n):ans.append(p);p=rot(p,c,s)
    assert p==ans[0];return ans
P=convpoly(8,O,a*a/rat(2),a*a/rat(2))
Q=convpoly(12,a**3/b,b/rat(2),rat(1,2))
area=lambda P:sum((det(p,q) for p,q in edges(P)),Z)/rat(2)
assert area(P)==area(Q)
d=rat(3,4); T=[(d,Z),(-d/rat(2),b*d/rat(2)),(-d/rat(2),-b*d/rat(2))]
R=[(O,Z),(O,Z),(rat(9999,10001),rat(200,10001))]
assert all(c*c+s*s==O for c,s in R)
def F(i,p):return add(rot(p,*R[i]),T[i])
def G(i,p):return rot(sub(p,T[i]),R[i][0],-R[i][1])
def clip(P,T):
    out=P[:]
    for u,h in lines(T):
        new=[]
        for p,q in edges(out):
            vp,vq=dot(u,p)-h,dot(u,q)-h
            sp,sq=sgn(vp),sgn(vq)
            if sp<=0:new.append(p)
            if sp*sq<0:new.append(add(p,mul(sub(q,p),vp/(vp-vq))))
        out=new
        if not out:break
    assert out and sgn(area(out))>0
    return out
Ks=[clip(P,[G(i,p) for p in Q]) for i in range(3)]
Ts=[[F(i,p) for p in Ks[i]] for i in range(3)]
def orientcmp(u,v):
    def half(w):return 0 if sgn(w[1])>0 or not w[1] and sgn(w[0])>0 else 1
    if half(u)!=half(v):return half(u)-half(v)
    return -sgn(det(u,v))
def sup(P,v):
    h=dot(P[0],v)
    for p in P[1:]:
        g=dot(p,v)
        if sgn(g-h)>0:h=g
    return h
def exact_support_tests(polys):
    us=sorted([u for P in polys for u in normals(P)],key=cmp_to_key(orientcmp))
    U=[]
    for u in us:
        if not U or orientcmp(U[-1],u):U.append(u)
    assert all(sgn(det(u,v))>0 for u,v in zip(U,U[1:]+U[:1]))
    S=[[sup(P,u) for u in U] for P in polys]
    runs=[]
    for i in range(3):
        for j in range(3):
            if i==j:continue
            sig=[sgn(a-b)>0 for a,b in zip(S[i],S[j])]
            count=int(all(sig)) or sum(p and not sig[k-1] for k,p in enumerate(sig))
            assert count<=1
            runs.append(count)
    return len(U),runs
def cover(host,polys):
    # Origin is a genuine interior point of all three envelopes in the tag;
    # rim coverage then gives exact closed solid coverage by radial segments.
    assert all(sgn(h)>0 for P in polys for u,h in lines(P))
    for v,w in edges(host):
        ans=[]
        for P in polys:
            l,h=Z,O;ok=True
            for u,k in lines(P):
                start=dot(u,v);change=dot(u,sub(w,v));bound=k-start
                z=sgn(change)
                if z==0:
                    if sgn(bound)<0:ok=False;break
                else:
                    q=bound/change
                    if z>0 and sgn(q-h)<0:h=q
                    if z<0 and sgn(q-l)>0:l=q
            if ok and sgn(h-l)>=0:ans.append((l,h))
        ans.sort(key=cmp_to_key(lambda e,f:sgn(e[0]-f[0])))
        end=Z
        for l,h in ans:
            assert sgn(l-end)<=0
            if sgn(h-end)>0:end=h
        assert end==O
    for P in polys:
        assert all(sgn(dot(u,p)-h)<=0 for p in P for u,h in lines(host))
cover(P,Ks);cover(Q,Ts)
for tag,B in [('octagon',Ks),('dodecagon',Ts)]:
    m,v=exact_support_tests(B)
    print(tag,'hull vertices',[len(p) for p in B],'normal rays',m,'ordered-pair positive runs',v)
print('PASS: both closed covers, interior common triples, equal areas, six exact cyclic sign tests in both tags.')
# Exact reverse-Hall obstruction: the three distinct targets f_i(0)
# are interior points with a single geometrically eligible preimage each.
assert all(all(sgn(dot(u,t)-h)<0 for u,h in lines(Q)) for t in T)
for i in range(3):
    for j in range(3):
        if i!=j:
            x=G(j,T[i])
            assert dot(x,x)==rat(27,16) and sgn(dot(x,x)-O)>0
print('PASS: all three target points force the same source zero; small disks fail reverse Hall.')
