"""Certified source-alignment obstruction; see remote_zero_corner_tangent_direction.md."""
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
# affine columns: p_x,p_y, common base switch x, landing t, constant
def site(x,y):
    v=np.zeros((2,5),dtype=np.int64)
    v[:,4]=[2*x,2*y]
    return v
O=site(0,H);Vj=site(-R,0);Vk=site(R,0)
X=site(0,0);X[0,2]=2*F
P=site(0,0);P[0,0]=P[1,1]=2*F
# Source direction from Vj to V; its right perpendicular points inward.
e=np.array([F//2,Z//2],dtype=np.int64)
w=np.array([Z//2,-F//2],dtype=np.int64)
pj=Vj.copy();pj[:,3]=2*e
pend=pj.copy();pend[:,4]+=2*w
IJ=[(i,j) for i in range(7) for j in range(i+1,7)]
I=np.array([x[0] for x in IJ]);J=np.array([x[1] for x in IJ])
lens=np.array([0,0,0,0,0,1,1],dtype=np.int64)
host=np.array([[0,-F],[Z,F],[-Z,F]],dtype=np.int64)
hostB=np.array([0,2*F*H,2*F*H],dtype=np.int64)
def matrix(b,k,c,l,q,sign):
    a=vdir(b,k,0);bdir=rot(a)
    u=vdir(c,l,q);norm=rot(u);n=(sign*norm[0],sign*norm[1])
    un=np.array([u,n],dtype=np.int64);ww=np.array([a,bdir],dtype=np.int64)
    pp=np.stack([O,X,pj,pend,P,P,P]);pp[5,:,4]+=2*un[0]
    pp[6,:,4]+=2*un[1];pp[6,:,3]-=2*un[1]
    dif=pp[I]-pp[J]
    W=np.einsum('ij,ljk->ilk',ww,dif).reshape(-1,5)
    Hw=np.einsum('ij,ljk->lik',host,pp[[2,3,4,5,6]]).reshape(-1,5)
    Du=np.einsum('ij,ljk->lik',un,np.stack([Vk-P,X-P])).reshape(-1,5)
    Dj=np.array([w,-e])@(X-pj)
    scal=np.zeros((4,5),dtype=np.int64)
    scal[0,2]=G;scal[1,2]=-G;scal[2,3]=G;scal[3,3]=-G
    A=np.concatenate([W,-W,Hw,Du,-Du,Dj,-Dj,scal])
    # t>=1/sqrt(3) is relaxed to >= 0.577 (squared rational verification).
    assert 3*577**2<1000**2
    base=np.r_[np.full(2*len(W),G),np.tile(hostB,5),
            np.full(len(Du),G),np.zeros(len(Du),dtype=np.int64),
            np.full(2,G),np.zeros(2,dtype=np.int64),
            2*F*R,2*F*R,G,-(577*G//1000)]
    tden=1<<(k+1);uden=1<<(l+1)
    wp=cdiv(13*G,4*tden)+(2*G*(lens[I]+lens[J])+uden-1)//uden
    hp=np.array([cdiv(4*G*z,uden) for z in [0,0,0,1,1]])
    pad=np.r_[np.tile(wp,4),np.repeat(hp,3),
          np.full(2*len(Du),cdiv(13*G,4*uden)),0,0,0,0,0,0,0,0]+64*G//F
    return A[:,:4],base-A[:,4]+pad
def excluded(A,B):
    # Numerical suggestion only; no status or floating inequality is a proof.
    a=A.astype(float)/G; b=B.astype(float)/G
    lp=linprog([0,0,0,0,1],A_ub=np.column_stack([a,-np.ones(len(a))]),b_ub=b,
               bounds=[(-2,2)]*4+[(None,None)],method='highs')
    if not lp.success:return False
    lam=[max(0,round(-v*1000000)) for v in lp.ineqlin.marginals]
    # Deliberately do the final dot products in unbounded Python integers.
    Btot=sum(m*int(v) for m,v in zip(lam,B) if m)
    Atot=[sum(m*int(v) for m,v in zip(lam,A[:,j]) if m) for j in range(4)]
    return Btot+2*sum(abs(v) for v in Atot)<0

def check(q,s):
    stack=[(0,0,0,0)];vis=pr=deep=0
    while stack:
        b,k,c,l=stack.pop();vis+=1;deep=max(deep,k+l)
        if excluded(*matrix(b,k,c,l,q,s)):pr+=1;continue
        if k+l>=24:raise RuntimeError(('not certified',q,s,b,k,c,l))
        if k<=l:stack.extend([(2*b,k+1,c,l),(2*b+1,k+1,c,l)])
        else:stack.extend([(b,k,2*c,l+1),(b,k,2*c+1,l+1)])
    assert vis==2*pr-1
    return (q,s,vis,pr,deep)
if __name__=='__main__':
    if len(sys.argv)==3:print(*check(int(sys.argv[1]),int(sys.argv[2])),flush=True)
    else:
        for q in range(4):
            for s in [-1,1]:print(*check(q,s),flush=True)
