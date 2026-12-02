"""Standalone exact verifier of the finite stationary marginal dual."""
import json
import sys
from fractions import Fraction
from itertools import product
from pathlib import Path

def verify(cert):
    p=Fraction(cert['p']);a,b=p.numerator,p.denominator
    r,K,D=cert['r'],cert['K'],cert['round_den'];S=K+2
    assert 0<=p<=1 and r>=2 and K>=1 and D>0
    scale=b**(r-1);m=S**(r-1)
    eq=dict(cert['eq']);ub=dict(cert['ub'])
    assert len(eq)==len(cert['eq']) and len(ub)==len(cert['ub'])
    assert all(0<=j<1+m+2**r and isinstance(v,int) for j,v in eq.items())
    assert all(0<=j<sum(S**k for k in range(1,r)) and isinstance(v,int) and v<=0 for j,v in ub.items())
    def idx(x,base=S):
        j=0
        for v in x:j=j*base+v
        return j
    def cap(v):return v if v<K else K+(v-K)%2
    for x in product(range(S),repeat=r):
        lhs=scale*(eq.get(0,0)+eq.get(1+idx(x[:-1]),0)-eq.get(1+idx(x[1:]),0)+eq.get(1+m+idx([v%2 for v in x],2),0))
        start=0
        for k in range(2,r+1):
            lhs-=scale*ub.get(start+idx(x[:k-1]),0)
            if all(v<K for v in x[:k]):
                for bits in product((0,1),repeat=k-1):
                    y=tuple(cap(u+v if z else abs(u-v)) for u,v,z in zip(x[:k],x[1:k],bits))
                    w=b**(r-k)*a**sum(bits)*(b-a)**(k-1-sum(bits))
                    lhs+=w*ub.get(start+idx(y),0)
            start+=S**(k-1)
        assert lhs<=x[0]*D*scale,(x,lhs,x[0]*D*scale)
    lower=Fraction(eq.get(0,0)*2**r+sum(eq.get(1+m+j,0) for j in range(2**r)),D*2**r)
    assert lower==Fraction(cert['lower'])
    return lower

if __name__=='__main__':
    path=Path(sys.argv[1]) if len(sys.argv)>1 else Path(__file__).with_name('dual_example.json')
    print('PASS',verify(json.loads(path.read_text())))
