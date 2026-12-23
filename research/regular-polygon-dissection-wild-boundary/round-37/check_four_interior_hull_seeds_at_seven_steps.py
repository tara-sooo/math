"""Four strictly interior forced markers reject the seven-step 3x4 control.
Exact comparison by rational outer intervals. Python 3, standard library.
"""
from fractions import Fraction as F
class I:
    def __init__(self,a,b=None):
        if isinstance(a,I): self.l,self.h=a.l,a.h
        else: self.l,self.h=F(a),F(a if b is None else b)
        assert self.l<=self.h
    def __add__(x,y):
        y=I(y);return I(x.l+y.l,x.h+y.h)
    __radd__=__add__
    def __neg__(x):return I(-x.h,-x.l)
    def __sub__(x,y):return x+(-I(y))
    def __rsub__(x,y):return I(y)-x
    def __mul__(x,y):
        y=I(y);m=[a*b for a in (x.l,x.h) for b in (y.l,y.h)]
        return I(min(m),max(m))
    __rmul__=__mul__
def alg(n,k,value):
    a,b=F(n,10**9),F(n+1,10**9)
    assert 0<a<b and a**k<value<b**k
    return I(a,b)
H=alg(1316074012,4,F(3)); R=alg(759835685,4,F(1,3)); Z=alg(1732050807,2,F(3))
V=[(I(0),H),(-R,I(0)),(R,I(0))]
Y=[tuple(I(F(n,10**7)) for n in p) for p in ((9610474,9976787),(1130742,22041),(9978797,1420081))]
def mat(t,e):
    c=(1-t*t)/(1+t*t);s=2*t/(1+t*t);assert c*c+s*s==1
    return ((c,-e*s),(s,e*c))
M=[mat(F(t,10**7),e) for t,e in ((43790966,-1),(2498541,1),(-7180252,-1))]
def sub(v,w):return tuple(a-b for a,b in zip(v,w))
def add(v,w):return tuple(a+b for a,b in zip(v,w))
def mul(m,v):return tuple(sum((I(c)*d for c,d in zip(row,v)),I(0)) for row in m)
def move(tag,i,p):
    if tag:return add(V[i],mul(tuple(zip(*M[i])),sub(p,Y[i])))
    return add(Y[i],mul(M[i],sub(p,V[i])))
def slacks(tag,p):
    a,b=p
    return (a,b,1-a,1-b) if tag else (b,H-b+Z*a,H-b-Z*a)
marg=[]
def inside(tag,p):marg.append(min(s.l for s in slacks(tag,p)))
def outside(tag,p):marg.append(-min(s.h for s in slacks(tag,p)))
def single(tag,i,p):
    inside(tag,p)
    for j in range(3):
        (inside if j==i else outside)(1-tag,move(tag,j,p))
def weights(abc):
    assert sum(abc)==10
    return tuple(sum((I(F(w,10))*p[k] for w,p in zip(abc,V)),I(0)) for k in (0,1))
S1=weights([1,8,1]); S2=weights([1,1,8])
Q1=(I(F(8,10)),I(F(9,10)));Q2=(I(F(1,10)),I(F(9,10)))
for t,i,p in ((0,1,S1),(0,2,S2),(1,1,Q1),(1,2,Q2)):single(t,i,p)
A,A1=move(0,1,S1),Q1;B,B1=move(0,2,S2),Q2
for p in (A,A1):outside(0,move(1,2,p))
for p in (B,B1):outside(0,move(1,1,p))
def ori(a,b,c):
    u,v=sub(b,a),sub(c,a)
    return u[0]*v[1]-u[1]*v[0]
v=[-ori(A,A1,B),ori(A,A1,B1),ori(B,B1,A),-ori(B,B1,A1)]
assert min(marg)>F(1,10000) and min(s.l for s in v)>F(31,100)
print("strict host/mask rows:",len(marg),"lower margin >",min(marg).__floor__() if min(marg)>=1 else f"{(1000000*min(marg)).__floor__()}/1000000")
print("four proper-crossing orientation lower bounds (times 10^-6):",[(s.l*1000000).__floor__() for s in v])
print("PASS: four open singleton seeds; disjoint private hull differences cannot have crossing chords")
