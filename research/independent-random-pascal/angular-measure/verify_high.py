from fractions import Fraction as F
from itertools import product
from functools import lru_cache
from math import lcm
import json,sys
Q=10**9
K=[F(i,4) for i in range(4)]
def dot(a,b):return sum(x*y for x,y in zip(a,b))
def mix(a,b,t):return tuple(x+t*(y-x) for x,y in zip(a,b))
def sub(a,b,k=1):return tuple(x-k*y for x,y in zip(a,b))
E=[tuple(F(i==j) for i in range(3)) for j in range(3)]
A,B,C=E
Y=[sub(A,B,-1),sub(A,B),sub(B,A)]
Z=[sub(B,C,-1),sub(B,C),sub(C,B)]
LINES=[sub(A,B),sub(B,C)]
for a,b in [(A,B),(B,C)]+list(product(Y,Z)):
    LINES += [sub(a,b),*[sub(a,b,k) for k in K],*[sub(b,a,k) for k in K]]
def clip(poly,l,sgn):
    out=[]
    for a,b in zip(poly,poly[1:]+poly[:1]):
        u,v=sgn*dot(a,l),sgn*dot(b,l)
        if u>=0:out.append(a)
        if u*v<0:out.append(mix(a,b,u/(u-v)))
    return out
def arrangement():
    polys=[E]
    for l in LINES:
        nxt=[]
        for poly in polys:
            v=[dot(a,l) for a in poly]
            if min(v)<0<max(v):nxt.extend([clip(poly,l,1),clip(poly,l,-1)])
            else:nxt.append(poly)
        polys=nxt
    return [(poly[0],poly[i],poly[i+1]) for poly in polys for i in range(1,len(poly)-1)]
def args(a,b):
    m,M=min(a,b),max(a,b)
    return (a,b,*[max(F(0),m-k*M) for k in K])
def values(x):
    a,b,c=x
    return args(a,b)+args(b,c)+tuple(v for i,j in product([0,1],repeat=2) for v in args(a+b if i else abs(a-b),b+c if j else abs(b-c)))
@lru_cache(maxsize=300000)
def power(t,s):
    if not 0<=t<=1:raise ValueError(t)
    if t==0:return (0,0)
    if t==1:return (Q,Q)
    a,b=s.numerator,s.denominator
    rhs=t.numerator**a*Q**b;den=t.denominator**a
    n=int(float(t)**float(s)*Q)
    while n**b*den>rhs:n-=1
    while (n+1)**b*den<=rhs:n+=1
    if not n**b*den<=rhs<(n+1)**b*den:raise ArithmeticError('root')
    return (n,n+1)
def weights(c,p0,p1):
    c=[c[0],*c];res=[]
    for k in range(3):
        w=[-F(1,2)]*2
        for i,j in product([0,1],repeat=2):
            a,b=(p0,p1) if i else (1-p0,1-p1)
            d,e=(p0,p1) if j else (1-p0,1-p1)
            w.append([a*d,(a*e+b*d)/2,b*e][k])
        res.append([v*t for v in w for t in c])
    return res
def verify(cert,triangles,maxdepth=12):
    p0,p1,s0,s1=map(F,cert['box']);c=list(map(F,cert['c']))
    if not (0<=p0<=p1<=1 and F(3,2)<=s0<=s1 and (s1<=2 or s0>=2) and len(c)==5):raise ValueError(cert)
    ws=[]
    for w in weights(c,p0,p1):
        d=lcm(*(v.denominator for v in w));ww=[int(v*d) for v in w]
        curvature = F(1,3) if s1<=2 else F(4,7)/s0**2
        err=F(sum(max(0,v) for v in ww),8)*curvature*(s1-s0)**2*Q
        ws.append((ww,d,err))
    n=0;margin=F(1);maxd=0
    @lru_cache(maxsize=100000)
    def vb(v):
        out=[]
        for s in set([s0,s1]):
            pp=[power(t,s) for t in v]
            out.append(tuple(sum(w*(a if w>=0 else b) for w,(a,b) in zip(ww,pp)) for ww,d,err in ws))
        return tuple(min(q[k] for q in out) for k in range(3))
    todo=[(tuple(values(x) for x in tri),0) for tri in triangles]
    while todo:
        tri,dep=todo.pop();n+=1;maxd=max(dep,maxd)
        bounds=[vb(v) for v in tri]
        exp = F(2) if s0>=2 else (F(7,4) if s0>=F(7,4) else F(3,2))
        gap = s1*(s1-1)/8 if s1>2 else F(1,4)
        oscill=[power(max(t)-min(t),exp)[1] for t in zip(*tri)]
        lo=min((min(b[k] for b in bounds)-gap*sum(max(0,w)*h for w,h in zip(ww,oscill))-err)/(d*Q) for k,(ww,d,err) in enumerate(ws))
        if lo>0:
            margin=min(margin,lo);continue
        if dep>=maxdepth:raise RuntimeError(f'unverified triangle, depth={dep}, bound={lo}, {cert}')
        a,b,c=tri;ab=mix(a,b,F(1,2));ac=mix(a,c,F(1,2));bc=mix(b,c,F(1,2))
        todo.extend([(t,dep+1) for t in [(a,ab,ac),(ab,b,bc),(ac,bc,c),(ab,ac,bc)]])
    print('PASS',cert['box'],'nodes',n,'depth',maxd,'margin >=',float(margin),'exact',margin,flush=True)
    return margin
def main():
    certs=json.load(open(sys.argv[1] if len(sys.argv)>1 else 'certificates.json'))
    tris=arrangement();print('initial triangles',len(tris),flush=True)
    for c in certs:verify(c,tris)
if __name__=='__main__':main()
