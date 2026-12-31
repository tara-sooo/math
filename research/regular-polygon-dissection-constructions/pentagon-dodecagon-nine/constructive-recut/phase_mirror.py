"""An exact new phase of the ten-cell strip where the two-step return is a reflection."""
import sys
from pathlib import Path
here=Path(__file__).resolve().parent
sys.path.insert(0,str(here.parent/'orbit')); saved=sys.argv[:];sys.argv=[sys.argv[0],str(here.parent)]
import return_exact as R
sys.argv=saved
from audit_positive_geometry import simple_ccw,certify_regular
from collections import defaultdict
import check_positive_patches as H
def data(tau=None):
    if tau is None:tau=(5-R.r3)/4
    assert R.phase(7,R.CASES[7][0])<tau<R.phase(7,R.CASES[7][2])
    aa,bb=R.variants(R.cells(7,tau),0,1)
    L='ABCDEFGHIJ';S=dict(zip(L,aa));T=dict(zip(L,bb))
    sel='0140000000';G={i:list(R.matches(S[i],T[i]))[int(sel[k])]for k,i in enumerate(L)}
    return S,T,G,{i:R.inverse(v) for i,v in G.items()}
def partial():
    S,T,G,Ginv=E=data()
    p,q,xs,ys=R.make(E,'JBCH',2)
    assert q[2]==-1 and R.prod(q,q)==R.E and q!=R.E
    assert len(p)==6 and 6421*R.ONE<10000*R.twice(p)/R.twice(S['H'])<6422*R.ONE
    print('tau=(5-sqrt(3))/4, exact reflection, residual H stays congruent')
    print('H assigned',float(R.twice(p)/R.twice(S['H'])),'NOT a nine-piece construction')
    return E,p,q,xs,ys
def identity():
    tau=39*R.ONE/50; E=data(tau); w=''.join(('BF','BJ','BI','FJ','CI','FJ','BI','BF','BJ','CB','CF','BH'))
    p,q,xs,ys=R.make(E,w,1)
    assert q==R.E and len(p)==4 and len(xs)==len(ys)==12
    share=R.twice(p)/R.twice(E[0]['H'])
    assert 860*R.ONE<100000*share<861*R.ONE
    print('tau=39/50, twelve legal steps, EXACT identity in H, matched share',float(share))
    return E,p,q,xs,ys
if __name__=='__main__':partial();identity()

