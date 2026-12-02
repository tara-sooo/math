"""Finite outer LP for stationary integer laws; rationally validated dual bound.
Requires numpy and scipy. Alphabet 0..K+1, with K,K+1 meaning high values of
matching parity. All transition constraints involving a high parent are relaxed.
"""
from itertools import product
from fractions import Fraction
from collections import defaultdict
import numpy as np
from scipy.sparse import coo_matrix
from scipy.optimize import linprog

def solve(p,r,K,round_den=10**8):
    a,b=p.numerator,p.denominator; S=K+2; scale=b**(r-1)
    words=list(product(range(S),repeat=r)); n=len(words)
    def idx(x,base=S):
        j=0
        for u in x:j=j*base+u
        return j
    Erow=[]; Ecol=[]; Eval=[]; Urow=[]; Ucol=[]; Uval=[]
    def eadd(i,j,v):Erow.append(i);Ecol.append(j);Eval.append(v)
    def uadd(i,j,v):Urow.append(i);Ucol.append(j);Uval.append(v)
    m=S**(r-1); eqn=1+m+2**r; rhs=np.zeros(eqn);rhs[0]=1;rhs[1+m:]=2.**(-r)
    starts={}; z=0
    for k in range(2,r+1):starts[k]=z;z+=S**(k-1)
    def cap(v):return v if v<K else K+(v-K)%2
    for j,x in enumerate(words):
        eadd(0,j,1);eadd(1+idx(x[:-1]),j,1);eadd(1+idx(x[1:]),j,-1)
        eadd(1+m+idx([v%2 for v in x],2),j,1)
        for k in range(2,r+1):
            start=starts[k];uadd(start+idx(x[:k-1]),j,-scale)
            if any(v>=K for v in x[:k]):continue
            opts=[]
            for u,v in zip(x[:k],x[1:k]):
                d=cap(abs(u-v));s=cap(u+v)
                opts.append(((d,b),) if d==s else ((d,b-a),(s,a)))
            for branch in product(*opts):
                y=tuple(v for v,w in branch);w=b**(r-k)
                for v,c in branch:w*=c
                uadd(start+idx(y),j,w)
    E=coo_matrix((np.array(Eval,dtype=np.int64),(Erow,Ecol)),shape=(eqn,n)).tocsr()
    U=coo_matrix((np.array(Uval,dtype=np.int64),(Urow,Ucol)),shape=(z,n)).tocsr()
    obj=np.array([x[0] for x in words],dtype=np.int64)
    sol=linprog(obj,A_ub=U.astype(float)/scale,b_ub=np.zeros(z),A_eq=E,b_eq=rhs,bounds=(0,None),method='highs')
    if not sol.success:raise RuntimeError(sol.message)
    # Exact verification after rounding dual variables. All calculations fit int64
    # for the tested sizes; use object integers for the final residual check.
    ye=np.rint(sol.eqlin.marginals*round_den).astype(np.int64)
    yu=np.minimum(0,np.rint(sol.ineqlin.marginals*round_den).astype(np.int64))
    # Pure Python integers for certificate verification (no overflow).
    Ec=E.tocsc(); Uc=U.tocsc()
    def dot_col(M, y, j):
        return sum(int(M.data[k])*int(y[M.indices[k]])
                   for k in range(M.indptr[j],M.indptr[j+1]))
    def residual(j):
        return int(obj[j])*round_den*scale-dot_col(Ec,ye,j)*scale-dot_col(Uc,yu,j)
    repair=max(0,(-min(residual(j) for j in range(n))+scale-1)//scale)
    ye[0]-=repair
    assert min(residual(j) for j in range(n))>=0
    assert np.max(yu)<=0
    lower=Fraction(int(ye[0])*2**r+sum(map(int,ye[1+m:])),round_den*2**r)
    return sol.fun,lower,n,z,repair

if __name__=='__main__':
    for p in map(Fraction,['1/100','1/20','1/10','3/20']):
        for r,K in [(3,4),(4,4),(4,6)]:
            val,lo,n,z,rep=solve(p,r,K)
            print(p,r,K,n,z,val,lo,float(lo),rep,flush=True)
