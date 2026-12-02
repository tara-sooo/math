"""Candidate generator; never a proof. Round coefficients, then run verify.py."""
from search import *
import json

centers=[(.175,2),(.1794,1.95),(.185,1.85),(.19,1.8),(.195,1.75),(.198,1.7)]
base_boxes=[(.175,.19805,2,2),(.1794,.19805,1.94,1.97),(.185,.19805,1.845,1.88),(.19,.19805,1.79,1.83),(.195,.19805,1.74,1.78),(.198,.19805,1.69,1.73)]
extra_boxes=[(.175,.19805,1.99,2),(.1794,.19805,1.97,1.99),(.1794,.19805,1.92,1.94),(.185,.19805,1.88,1.92),(.19,.19805,1.83,1.845),(.195,.19805,1.78,1.79),(.198,.19805,1.73,1.74)]

def robust(box,n=100):
    pl,ph,sl,sh=box;X=grid(n);ks=np.arange(4)/4;mats=[]
    for s in (sl,sh):
        a=matrix(X,pl,s,ks);b=matrix(X,ph,s,ks);m=matrix(X,(pl+ph)/2,s,ks)
        mats.extend([a,b,2*m-(a+b)/2])
    A=np.vstack(mats)
    res=linprog([0]*5+[-1],A_ub=np.column_stack([-A,np.ones(len(A))]),b_ub=np.zeros(len(A)),bounds=[(-1,1)]*5+[(None,None)],method='highs')
    if not res.success:raise RuntimeError(res.message)
    return res.x

def make(box,x):
    print(box,'candidate margin',x[-1]);return dict(box=list(map(str,box)),c=[str(round(float(v),5)) for v in x[:-1]])

if __name__=='__main__':
    base=[make(b,search(p,s,100,4)[0]) for (p,s),b in zip(centers,base_boxes)]
    extra=[make(b,robust(b)) for b in extra_boxes]
    json.dump(base+extra,open('candidates.json','w'),indent=2)
