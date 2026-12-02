import numpy as np
from scipy.optimize import linprog
from itertools import product

def grid(n):
    return np.array([(i,j,n-i-j) for i in range(n+1) for j in range(n-i+1)],dtype=float)/n

def basis(a,b,s,ks):
    a,b=np.broadcast_arrays(a,b)
    m=np.minimum(a,b); M=np.maximum(a,b)
    return np.stack([a**s+b**s, *[np.maximum(m-k*M,0)**s for k in ks]],axis=-1)

def matrix(x,p,s,ks):
    a,b,c=x.T
    mat=-(basis(a,b,s,ks)+basis(b,c,s,ks))/2
    for i,j in product([0,1],repeat=2):
        y=a+b if i else abs(a-b); z=b+c if j else abs(b-c)
        mat+=p**(i+j)*(1-p)**(2-i-j)*basis(y,z,s,ks)
    return mat

def search(p,s,n=120,k=20):
    ks=np.arange(k)/k
    A=matrix(grid(n),p,s,ks)
    # l1 bound via coefficient box; normalize via positive margin not potential sign
    res=linprog([0]*(k+1)+[-1],A_ub=np.column_stack([-A,np.ones(len(A))]),b_ub=np.zeros(len(A)),bounds=[(-1,1)]*(k+1)+[(None,None)],method='highs')
    return res.x,ks
if __name__=='__main__':
    for p in [.178,.1794,.18,.185,.19,.195,.198]:
        for s in [1,1.5,1.8,1.9,1.95,2]:
            x,k=search(p,s,60,12); print(p,s,x[-1],flush=True)
