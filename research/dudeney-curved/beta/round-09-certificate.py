from fractions import Fraction as F
from itertools import product
from math import isqrt

# Q[a], a^4=3, with the positive real root distinguished.
class K:
    def __init__(self,x=0):
        self.c=x.c if isinstance(x,K) else tuple(map(F,x)) if isinstance(x,(tuple,list)) else (F(x),F(0),F(0),F(0))
    def __add__(self,y):return K(tuple(a+b for a,b in zip(self.c,K(y).c)))
    __radd__=__add__
    def __neg__(self):return K(tuple(-a for a in self.c))
    def __sub__(self,y):return self+-K(y)
    def __rsub__(self,y):return K(y)+-self
    def __mul__(self,y):
        z=[F(0)]*4
        for i,a in enumerate(self.c):
            for j,b in enumerate(K(y).c):z[(i+j)%4]+=a*b*(3 if i+j>=4 else 1)
        return K(z)
    __rmul__=__mul__
    def inv(self):
        cols=[(self*K([int(i==j) for i in range(4)])).c for j in range(4)]
        m=[list(row)+[F(int(i==0))] for i,row in enumerate(zip(*cols))]
        for j in range(4):
            k=next(i for i in range(j,4) if m[i][j]);m[j],m[k]=m[k],m[j]
            v=m[j][j];m[j]=[x/v for x in m[j]]
            for i in range(4):
                if i!=j:
                    v=m[i][j];m[i]=[x-v*y for x,y in zip(m[i],m[j])]
        return K([row[-1] for row in m])
    def __truediv__(self,y):return self*K(y).inv()
    def sign(self):
        if not any(self.c):return 0
        D=10**12
        while True:
            n=isqrt(isqrt(3*D**4));lo,hi=F(n,D),F(n+1,D)
            L=sum(c*(lo if c>=0 else hi)**i for i,c in enumerate(self.c))
            H=sum(c*(hi if c>=0 else lo)**i for i,c in enumerate(self.c))
            if L>0:return 1
            if H<0:return -1
            D*=10
    def __lt__(self,y):return (self-K(y)).sign()<0
    def __le__(self,y):return (self-K(y)).sign()<=0
    def __gt__(self,y):return (self-K(y)).sign()>0
    def __ge__(self,y):return (self-K(y)).sign()>=0
    def __eq__(self,y):return self.c==K(y).c

def V(x,y):return (K(x),K(y))
def add(x,y):return tuple(a+b for a,b in zip(x,y))
def sub(x,y):return tuple(a-b for a,b in zip(x,y))
def sc(k,x):return tuple(K(k)*a for a in x)
def dot(x,y):return sum((a*b for a,b in zip(x,y)),K())
def det(x,y):return x[0]*y[1]-x[1]*y[0]
def tr(M):return tuple(zip(*M))
def mat(M,x):return tuple(dot(r,x) for r in M)
a=K([0,1,0,0]);h=a*a;r=K('0.31');e=K('0.0001')
A=(V(F(1,2),-h/2),V(h/2,F(1,2)))
p=(1-h*r*r)/(1+h*r*r);s=2*a*r/(1+h*r*r)
M=(V(p,s),V(s,-p))
assert p*p+s*s==1
t=V('-.2766','.3325');b=V('-1.1087','1.3326');q=V('-.4243',a/2)
T=[V(-1,0),V(1,0),V(0,h)]
N=[V(0,-1),V(h/2,F(1,2)),V(-h/2,F(1,2))];C=[K(0),h/2,h/2]
TH=list(zip(N,C))
def rectangle(l,r,b,t):return [V(l,b),V(r,b),V(r,t),V(l,t)]
def rectH(l,r,b,t):return [(V(-1,0),-l),(V(1,0),r),(V(0,-1),-b),(V(0,1),t)]
left,right=q[0]-a/2,q[0]+a/2
SH=rectH(left,right,K(0),a)
# halfplane n dot x <= c; clip inclusive.
def clip(P,n,c):
    if not P:return []
    out=[]
    for x,y in zip(P,P[1:]+P[:1]):
        u,v=c-dot(n,x),c-dot(n,y)
        if u>=0:out.append(x)
        if (u>0 and v<0) or (u<0 and v>0):out.append(add(x,sc(u/(u-v),sub(y,x))))
    return out

def area2(P):return sum((det(x,y) for x,y in zip(P,P[1:]+P[:1])),K())
def covered(P,polys):
    count=0
    for choice in product(*polys):
        Q=P[:]
        for n,c in choice:Q=clip(Q,sc(-1,n),-c)
        assert area2(Q)==0, ('positive outside area',count)
        count+=1
    return count

def pull(H,L,w):return [(mat(tr(L),n),c-dot(n,w)) for n,c in H]
def push(H,L,w):return [(mat(L,n),c+dot(mat(L,n),w)-e) for n,c in H]
# all perturbations ||delta t||,||delta b||<=e, |delta q_x|<=e, q_y=a/2 fixed.
# inner S for identity; more shrink for moving pieces.
P0=rectH(left+e,right-e,K(0),a)
P1=rectH(left+2*e,right-2*e,e,a-e)
assert covered(T,[P0,pull(P1,A,t),pull(P1,M,b)])==64
Souter=rectangle(left-e,right+e,K(0),a)
assert covered(Souter,[TH,push(TH,A,t),push(TH,M,b)])==27
print('Robust full source and target covers: 64 + 27 exact clipping cases PASS')

Ap=lambda x:add(mat(A,x),t)
Ai=lambda x:mat(tr(A),sub(x,t))
Bi=lambda x:mat(M,sub(x,b))
Bp=lambda x:add(mat(M,x),b)
ts=lambda x:[c-dot(n,x) for n,c in TH]
ss=lambda x:[c-dot(n,x) for n,c in SH]
y=V('.1881','.4856');g=[y,Ap(y)];g.append(Ap(Bi(g[-1])));g.append(Ap(Bi(g[-1])))
# Active sources form path: id, then B^-1 A, then B^-1 A B^-1 A.
active=[[True,False,False],[False,True,True],[False,True,True],[False,True,False]]
for j,z in enumerate(g):
    assert min(ss(z))>K('.04')
    for i,x in enumerate([z,Ai(z),Bi(z)]):
        if active[j][i]:assert min(ts(x))>K('.25')
        else:assert min(ts(x))<K('-.025')
# Exact physical distinctness of targets and the three active source positions.
assert len({tuple(v.c for v in z) for z in g})==4
for i in range(4):
    for j in range(i):assert dot(sub(g[i],g[j]),sub(g[i],g[j]))>K(".1")
src=[y,Bi(g[1]),Bi(g[2])]
assert len({tuple(v.c for v in z) for z in src})==3
assert Ai(g[1])==src[0] and Ai(g[2])==src[1] and Ai(g[3])==src[2]
print('Four-target Hall deficiency: exact slacks and three shared sources PASS')
# Forced triangle side d=2-sqrt(2h)<.14, over-enclose by homothety factor .07.
assert (K('1.86')*K('1.86'))<2*h
Y=[T[0],Ap(T[1]),Bp(T[2])]
for i,move in enumerate([lambda x:x,Ap,Bp]):
    for v in T:
        z=move(add(T[i],sc(K('.07'),sub(v,T[i]))))
        for j,marg in enumerate(ss(z)):
            if i==0 and j==2:assert marg>=0  # persistent bottom boundary
            else:assert marg>2*e
    for j in range(i):assert dot(sub(Y[i],Y[j]),sub(Y[i],Y[j]))>1
print('Forced corner triangles and robust separation PASS')
# Conjugation a -> -a fixes h; K contains a since s/a is nonzero Q(h).
c=mat(A,t)
for sign in [1,-1]:
    MM=(V(p,sign*s),V(sign*s,-p));z=add(b,sub(mat(MM,c),c));z2=dot(z,z);zm=dot(z,mat(MM,z));u2=(z2+zm)/2;v2=(z2-zm)/2
    assert u2>0 and v2>0
    ratio=v2/u2
    if sign==1:assert K(".27")<u2<K(".28") and K("2.14")<v2<K("2.16") and 7<ratio<9
    else:assert K("2.33")<u2<K("2.35") and K("1.61")<v2<K("1.63") and 0<ratio<1
print('Exact irrational centered displacement ratio and density PASS')
print('ALL CERTIFICATES PASSED')
