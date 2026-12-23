"""Exact three-step, uncolored true-rim transport obstructions for two controls.
Python 3 stdlib. Bounds use rational interval arithmetic only; no grid search.
"""
from fractions import Fraction as F

class I:
    def __init__(self, lo=0, hi=None):
        if isinstance(lo,I):self.a,self.b=lo.a,lo.b
        else:self.a,self.b=F(lo),F(lo if hi is None else hi)
        assert self.a<=self.b
    def __add__(self,o):
        o=I(o);return I(self.a+o.a,self.b+o.b)
    __radd__=__add__
    def __neg__(self):return I(-self.b,-self.a)
    def __sub__(self,o):return self+(-I(o))
    def __rsub__(self,o):return I(o)+(-self)
    def __mul__(self,o):
        o=I(o);rr=[self.a*o.a,self.a*o.b,self.b*o.a,self.b*o.b];return I(min(rr),max(rr))
    __rmul__=__mul__
def narrow(n):
    return I(F(n,10**9),F(n+1,10**9))
H=narrow(1316074012);R=narrow(759835685);A=narrow(1732050807)
for k,p,c in ((H,4,F(3)),(R,4,F(1,3)),(A,2,F(3))):
    assert k.a**p<c<k.b**p
V=[(I(0),H),(-R,I(0)),(R,I(0))]
def plus(a,b):return tuple(x+y for x,y in zip(a,b))
def minus(a,b):return tuple(x-y for x,y in zip(a,b))
def mat(M,x):return tuple(sum(a*b for a,b in zip(row,x)) for row in M)
def matrix(t,e):
    c=I((1-t*t)/(1+t*t));s=I(2*t/(1+t*t));return ((c,-e*s),(s,e*c))
def margins(tag,x):
    a,b=x
    if tag:return (a,1-a,b,1-b)
    return (b,(H-b+A*a)*F(1,2),(H-b-A*a)*F(1,2))
def thousandths(a,b):return (I(F(a,1000)),I(F(b,1000)))
def run(name,Y,M,root_tag,p,beta):
    def move(t,i,x):
        if t==0:return plus(Y[i],mat(M[i],minus(x,V[i])))
        return plus(V[i],mat(tuple(zip(*M[i])),minus(x,Y[i])))
    records=[]
    def visit(tag,x,word):
        i=word[-1];q=move(tag,i,x);rows=margins(1-tag,q);depth=len(word)
        m=depth*beta
        for k,x0 in enumerate(rows):
            if x0.b < -m:
                records.append((''.join(str(a) for a in word),'out',k));return
        assert depth<3 and all(x0.a>m for x0 in rows),(name,word)
        records.append((''.join(str(a) for a in word),'in',-1))
        for j in range(3):
            if j!=i:visit(1-tag,q,word+(j,))
    for i in range(3):visit(root_tag,p,(i,))
    print(name, 'beta=',str(beta), 'inner',sum(k=='in' for w,k,e in records),
          'outer',sum(k=='out' for w,k,e in records))
    print(' '.join(w+('+' if k=='in' else '-'+str(e)) for w,k,e in records))

sg=(-1,1,-1)
M0=((-A*F(1,2),I(F(1,2))),(I(F(1,2)),A*F(1,2)))
run('all-rank-two control',
 [thousandths(1000,975),thousandths(100,25),thousandths(975,25)],
 [M0,matrix(F(7,20),1),matrix(F(-11,20),-1)],0,(R*F(7,20),I(0)),F(13,1000))
run('both-rims-plus-common-points control',
 [thousandths(811,986),thousandths(703,14),thousandths(944,19)],
 [matrix(F(t,1000),e) for t,e in zip((10754,478,-567),sg)],
 1,(I(1),I(F(11,16))),F(32,1000))
