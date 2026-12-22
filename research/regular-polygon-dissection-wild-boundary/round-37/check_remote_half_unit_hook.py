"""Verified two-angle LP exclusion for a remote square mask and a long right-angle wing.
Every terminal decision is an integer inequality. The linear solver only
suggests nonnegative multipliers; neither its status nor a tolerance proves exclusion.
"""
import sys
from functools import lru_cache
import numpy as np
from scipy.optimize import linprog
F=1<<17; G=2*F*F
# Exact outward host constants, checked without numerical radicals.
def ifloor(pred,hi):
    a,b=0,hi
    while a+1<b:
        m=(a+b)//2
        if pred(m):a=m
        else:b=m
    return a
H=1+ifloor(lambda n:n**4<=3*F**4,2*F)
R=1+ifloor(lambda n:3*n**4<=F**4,2*F)
Z=ifloor(lambda n:n*n<=3*F*F,2*F)
assert (H-1)**4<=3*F**4<H**4 and 3*(R-1)**4<=F**4<3*R**4
def cdiv(a,b):return -((-a)//b)
def rot(v):return (-v[1],v[0])
@lru_cache(None)
def vdir(b,k,q):
    n,d=2*b+1,1<<(k+1); den=n*n+d*d
    v=(F*(d*d-n*n)//den,F*2*n*d//den)
    for j in range(q%4):v=rot(v)
    return v
P=np.zeros((2,4),dtype=np.int64);P[0,0]=P[1,1]=2*F
X=np.zeros_like(P);X[0,2]=2*F
O=np.zeros_like(P);O[1,3]=2*H
V=np.zeros_like(P);V[0,3]=-2*R
IJ=[(i,j) for i in range(5) for j in range(i+1,5)]
I=np.array([x[0] for x in IJ]);J=np.array([x[1] for x in IJ])
AL=[0,2,1,0,0] # twice the moving arm length
pairsum=np.array([AL[i]+AL[j] for i,j in IJ],dtype=np.int64)
host=np.array([[0,-F],[Z,F],[-Z,F]],dtype=np.int64)
hostB=np.array([0,2*F*H,2*F*H],dtype=np.int64)
def matrix(b,k,c,l,q,sign):
    tden=1<<(k+1);uden=1<<(l+1)
    a=vdir(b,k,0);bdir=rot(a)
    u=vdir(c,l,q);norm=rot(u);n=(sign*norm[0],sign*norm[1])
    un=np.array([u,n],dtype=np.int64);ww=np.array([a,bdir],dtype=np.int64)
    pp=np.stack([P,P,P,O,X]);pp[1,:,3]+=2*un[0];pp[2,:,3]+=un[1]
    dif=pp[I]-pp[J]
    W=np.einsum('ij,ljk->ilk',ww,dif).reshape(-1,4)
    Hw=np.einsum('ij,ljk->lik',host,pp[:3]).reshape(-1,4)
    Du=np.einsum('ij,ljk->lik',un,np.stack([V-P,X-P])).reshape(-1,4)
    la=np.array([1,-1])[:,None]*X[0];sxlo=2*F*R
    A=np.concatenate([W,-W,Hw,Du,-Du,la])
    base=np.r_[np.full(2*len(W),G),np.tile(hostB,3),
               np.full(len(Du),G),np.zeros(len(Du),dtype=np.int64),sxlo,sxlo]
    rt=cdiv(13*G,4*tden);ru=cdiv(13*G,4*uden);vpad=32*G//F
    # |d dir|<=2 dparameter, points in triangle have mutual separation < 1.52.
    wp=rt+(G*pairsum+uden-1)//uden
    hp=np.array([cdiv(2*G*z,uden) for z in AL[:3]],dtype=np.int64)
    pads=np.r_[np.tile(wp,4),np.repeat(hp,3),np.full(2*len(Du),ru),0,0]+vpad
    return A[:,:3],base-A[:,3]+pads
def excluded(A,B):
    # Numerical suggestion only; no status or floating inequality is a proof.
    a=A.astype(float)/G; b=B.astype(float)/G
    lp=linprog([0,0,0,1],A_ub=np.column_stack([a,-np.ones(len(a))]),b_ub=b,
               bounds=[(-2,2)]*3+[(None,None)],method='highs')
    if not lp.success:return False
    lam=[max(0,round(-v*1000000)) for v in lp.ineqlin.marginals]
    # Deliberately do the final dot products in unbounded Python integers.
    Btot=sum(m*int(v) for m,v in zip(lam,B) if m)
    Atot=[sum(m*int(v) for m,v in zip(lam,A[:,j]) if m) for j in range(3)]
    return Btot+2*sum(abs(v) for v in Atot)<0

def check(q,s):
    stack=[(0,0,0,0)];vis=pr=deep=0
    while stack:
        b,k,c,l=stack.pop();vis+=1;deep=max(deep,k+l)
        if excluded(*matrix(b,k,c,l,q,s)):pr+=1;continue
        if k+l>=27:raise RuntimeError(('not certified',q,s,b,k,c,l))
        if k<=l:stack.extend([(2*b,k+1,c,l),(2*b+1,k+1,c,l)])
        else:stack.extend([(b,k,2*c,l+1),(b,k,2*c+1,l+1)])
    assert vis==2*pr-1
    return (q,s,vis,pr,deep)
if __name__=='__main__':
    if len(sys.argv)==3:print(*check(int(sys.argv[1]),int(sys.argv[2])),flush=True)
    else:
        for q in range(4):
            for s in [-1,1]:print(*check(q,s),flush=True)
