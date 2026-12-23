"""Exact continuous bilateral depth-seven control on triangle and square.
Stdlib only: outward integer enclosures and exact rational interval unions.
No finite site sampling is used to establish full true-rim coverage.
"""
from fractions import Fraction as F
from itertools import combinations
D=10**12
def down(x):return x.numerator//x.denominator
def up(x):return -down(-x)
class I:
    def __init__(self,a,b=None):
        if isinstance(a,I):self.a,self.b=a.a,a.b;return
        self.a,self.b=down(F(a)*D),up(F(a if b is None else b)*D)
    @classmethod
    def raw(cls,a,b):
        v=object.__new__(cls);v.a,v.b=a,b;return v
    def __add__(a,b):
        b=I(b);return I.raw(a.a+b.a,a.b+b.b)
    __radd__=__add__
    def __neg__(a):return I.raw(-a.b,-a.a)
    def __sub__(a,b):return a+(-I(b))
    def __rsub__(a,b):return I(b)+(-a)
    def __mul__(a,b):
        b=I(b);p=(a.a*b.a,a.a*b.b,a.b*b.a,a.b*b.b)
        return I.raw(min(p)//D,-((-max(p))//D))
    __rmul__=__mul__
def alg(n,k,v):
    a,b=F(n,10**9),F(n+1,10**9);assert a**k<v<b**k;return I(a,b)
h=alg(1316074012,4,3);r=alg(759835685,4,F(1,3));z=alg(1732050807,2,3)
V=[(I(0),h),(-r,I(0)),(r,I(0))]
Q=[(I(0),I(0)),(I(1),I(0)),(I(1),I(1)),(I(0),I(1))]
P=[V,Q];SCALE=10**7
Y=[tuple(I(F(a,SCALE)) for a in q) for q in [(9610474,9976787),(1130742,22041),(9978797,1420081)]]
A=[]
for k,e in [(43790966,-1),(2498541,1),(-7180252,-1)]:
    t=F(k,SCALE);c=(1-t*t)/(1+t*t);s=2*t/(1+t*t)
    assert c*c+s*s==1
    A.append(((c,-e*s),(s,e*c)))
def vadd(x,y):return tuple(a+b for a,b in zip(x,y))
def sub(x,y):return tuple(a-b for a,b in zip(x,y))
def mv(m,x):return tuple(sum(I(a)*v for a,v in zip(row,x)) for row in m)
def move(t,i,x):
    if not t:return vadd(Y[i],mv(A[i],sub(x,V[i])))
    return vadd(V[i],mv(tuple(zip(*A[i])),sub(x,Y[i])))
def guards(t,x):
    a,b=x
    if t:return (a,b,1-a,1-b)
    return (b,(h-b+z*a)*F(1,2),(h-b-z*a)*F(1,2))
def lerp(a,b,t):return tuple(v*(1-t)+w*t for v,w in zip(a,b))
def ratio(n,d):return I(F(n,d))
def below(tag,p,i,depth,maxdepth,beta):
    q=move(tag,i,p);m=guards(1-tag,q)
    if min(x.b for x in m)<-beta*depth*D:return 1
    assert depth<maxdepth and all(x.a>beta*depth*D for x in m)
    return sum(below(1-tag,q,j,depth+1,maxdepth,beta) for j in range(3) if j!=i)
def rays(t,e,dep,beta):
    possible=[[] for _ in range(3)]
    def step(t,a,b,L,R,word):
        for i in range(3):
            if word and i==word[-1]:continue
            aa=move(t,i,a);bb=move(t,i,b);l,u=L,R
            # Every guard is linear in the same root parameter.
            for m,n in zip(guards(1-t,aa),guards(1-t,bb)):
                v=m.a-(len(word)+1)*beta*D;w=n.a-(len(word)+1)*beta*D
                if v<0 and w<0:l,u=1,0;break
                if v<0:w0=F(-v,w-v);l=max(l,w0)
                if w<0:w0=F(v,v-w);u=min(u,w0)
                if u<l:break
            if l>u:continue
            ww=word+(i,)
            if len(ww)==dep:possible[ww[0]].append((l,u,ww))
            else:step(1-t,aa,bb,l,u,ww)
    step(t,P[t][e],P[t][(e+1)%len(P[t])],F(0),F(1),())
    return possible
def cover(chain,rev):
    arr=sorted([(1-b,1-a,w) if rev else (a,b,w) for a,b,w in chain])
    end=F(0);words=[]
    for a,b,w in arr:
        if a>end:break
        if b>end:end=b;words.append(w)
    return end,words
BETA=F(1,10**5);total=0;owners=((0,1,2),(0,0,1,2))
for t in (0,1):
    for e in range(len(P[t])):
        rr=rays(t,e,7,BETA);i=owners[t][e];j=owners[t][(e+1)%len(P[t])]
        a,W=cover(rr[i],False)
        if i==j:
            assert a==1
            print('full',t,e,i,len(W))
        else:
            b,Z=cover(rr[j],True);assert a+b>=1
            k=up((1-b)*10**7);assert F(k,10**7)<=a
            print('switch',t,e,i,j,k,'/ 10000000',len(W),len(Z))
            W+=Z
        total+=len(W)
print('verified interval-chain extensions',total)
# One strict ordinary root no longer passes depth eight, even uncolored.
x=lerp(V[2],V[0],F(69,100))
leaves=sum(below(0,x,i,1,8,F(3,1000)) for i in range(3))
print('depth-eight strict dead leaves',leaves)
# Both tags have open geometric triple intersections.
for tag,cen in [(0,(-69,500)),(1,(645,526))]:
    q=tuple(ratio(a,1000) for a in cen)
    assert min(v.a for v in guards(tag,q))>D//10
    for i in range(3):assert min(v.a for v in guards(1-tag,move(tag,i,q)))>D//10
# Each named corner is strictly unique and all three tips land strictly inside.
for tag,H in enumerate(P):
    for i,q in enumerate(H):
        winner=owners[tag][i]
        for j in range(3):
            if j==winner:assert min(a.a for a in guards(1-tag,move(tag,j,q)))>D//100000
            else:assert min(a.b for a in guards(1-tag,move(tag,j,q)))< -D//10000
# Two-to-one area deficits in each direction: receiver first, disjoint preimages.
for tag,code,RHO in ((0,(-34,66),F(1,100)),(1,(82,57),F(1,50))):
    q=tuple(ratio(a,100) for a in code);x,y=[move(tag,i,q) for i in (0,2)]
    assert min(v.a for v in guards(tag,q))>RHO*D
    assert any(max(a.a,-a.b)>2*RHO*D for a in sub(x,y))
    for l,pt in ((0,x),(2,y)):
        assert min(v.a for v in guards(1-tag,pt))>RHO*D
        for j in range(3):
            if j!=l:assert min(v.b for v in guards(tag,move(1-tag,j,pt)))< -RHO*D
print('two strict fractional area failures and open common points')
# Relative motion g=f0^-1 f2 is a non-root-of-unity rotation. Relative h=f0^-1 f1
# moves its center: otherwise f0(c)=f1(c)=f2(c). Solve only the g fixed equation.
def mm(A,B):return tuple(tuple(sum(x*y for x,y in zip(a,b)) for b in zip(*B)) for a in A)
m=mm(tuple(zip(*A[0])),A[2])
assert m[0][0] not in (0,1,-1)
assert -1<m[0][0]<1 and m[0][0]*2 not in (-2,-1,0,1,2)
u=move(1,0,move(0,2,(I(0),I(0))))
aa,bb,cc,dd=1-m[0][0],-m[0][1],-m[1][0],1-m[1][1];det=aa*dd-bb*cc
assert det>0
cc0=((dd*u[0]-bb*u[1])*(1/det),(aa*u[1]-cc*u[0])*(1/det))
w=sub(move(0,0,cc0),move(0,1,cc0))
assert any(v.a>D//100 or v.b< -D//100 for v in w)
print('plane-dense relative translations')
