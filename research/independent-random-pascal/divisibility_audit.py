#!/usr/bin/env python3
"""Exact finite certificates for DIVISIBILITY.md. Python 3 stdlib only."""
from collections import defaultdict
from fractions import Fraction as F
from itertools import product

P=F(1,10)
SUPPORT_18_3=(0,17,18,37,54,79,108,109,127,144,233,234,252,303,305,306,323,324,343,344,360,362,379,397,402,415,432,450,650,664,667,685,975,993,1029,1101,1102,1300,1310,1318,1372,1408,1425,1643,1715,1734,1769,1950,1951,1969,2017,2040,2057,2058,2276,2280,2292,2329,2340,2401,2599,2690,2744,3431,3448,3466,3502,3520,3538,3572,3754,3792,3809,3894,3901,4080,4098,4115,4189,4205,4206,4224,4423,4495,4512,4513,4540,4730,4821,4839,5056,5109,5127,5144,5146,5148,5162,5186,5379,5380,5416,5434,5452,5469,5506,5509,5525,5706,5724,5796,5814)
ORIENTED_SUPPORT_18_3=(0,4,70,73,76,77,149,156,217,289,361,433,437,509,577,721,861,865,933,937,1009,1081,1212,1221,1225,1292,1298,1302,1369,1374,1376,1441,1448,1517,1589,1661,1729,1801,2602,2671,2741,2821,2889,2961,3033,3178,3182,3902,3974,4035,4050,4113,4117,4118,4120,4189,4261,4406,4410,4474,5202,5274,5342,5415,5488,5634,5702,5778,6506,6574,6646,6650,6718,6861,6862,6939,7006,7078,7798,7802,7874,7878,7942,8089,8161,8228,8233,8234,8239,8306,8378,9106,9170,9317,9389,9461,9529,9605,9606,9683,10398,10545,10617,10689,10761,10833,10905,10972,10974,10978,13006,13722,13724,13726,13793,13865,13937,14009,14081,14153,14298,14306,15019,15092,15168,15237,15309,15381,15530,15598,15602,15606,16322,16394,16461,16464,16468,16537,16609,16758,16822,16826,16898,17622,17694,17762,17837,17838,17982,18050,18054,18126,18202,18922,18998,19066,19209,19210,19287,19358,19426,19502,20226,20290,20294,20437,20509,20578,20580,20587,20595,20650,20726,20802,21518,21522,21665,21737,21809,21877,21957,22026,22031,22035,22102,22825,22897,23037,23109,23181,23185,23248,23257,23320,23325,23326)
DUAL_6_3={2:'-1/9',4:'-263/2250',6:'-1/9',8:'-7/250',9:'-7/2500',10:'-7/250',12:'-7/250',14:'-257/2500',16:'-1/10',18:'-1/10',19:'7/225',21:'83/2250',23:'83/2250',26:'-1/10',28:'-1/10',30:'-257/2500',32:'-7/250',33:'-13/2500',34:'-7/250',35:'-7/2500',36:'-7/250',38:'-1/5',39:'1/5',40:'9/125',43:'-13/250',46:'-4/45',48:'-983/20250',49:'-1/9',52:'7/250',56:'-187/2250',57:'218/225',58:'243/250',60:'1'}

def fold(x,M):
    return min(x%M,(-x)%M)

def model(M,r,p):
    # A x=b, unscaled rational equations, in the order below.
    full=list(product(range(M),repeat=r-1)); ff={w:i+1 for i,w in enumerate(full)}
    off=1+len(full)
    parity=list(product(range(2),repeat=r)); pp={w:i+off for i,w in enumerate(parity)}
    off2=off+len(parity)
    folds=list(product(range(M//2+1),repeat=r-1)); gg={w:i+off2 for i,w in enumerate(folds)}
    b=[F(0)]*(off2+len(folds)); b[0]=F(1)
    for i in pp.values(): b[i]=F(1,2**r)
    words=list(product(range(M),repeat=r))
    def column(w):
        a=defaultdict(F); a[0]=F(1)
        a[ff[w[:-1]]]+=1; a[ff[w[1:]]]-=1
        a[pp[tuple(x%2 for x in w)]]+=1
        a[gg[tuple(fold(x,M) for x in w[:-1])]]+=1
        for cs in product((0,1),repeat=r-1):
            z=tuple(fold(x+y if e else x-y,M) for x,y,e in zip(w,w[1:],cs))
            a[gg[z]]-=p**sum(cs)*(1-p)**(r-1-sum(cs))
        return {i:v for i,v in a.items() if v}
    return words,b,column

def oriented_model(M,r,p):
    # Record adjacent comparisons: h_i=1 if X_i>=X_(i+1), else 0.
    # Preserve full residues through the time update, not just folds.
    full=list(product(range(M),repeat=r-1))
    signs=list(product((0,1),repeat=r-1))
    ff={w:i+1 for i,w in enumerate(product(full,product((0,1),repeat=r-2)))}
    off=1+len(ff)
    pp={w:i+off for i,w in enumerate(product((0,1),repeat=r))}
    off2=off+len(pp); gg={w:i+off2 for i,w in enumerate(full)}
    b=[F(0)]*(off2+len(gg)); b[0]=F(1)
    for i in pp.values(): b[i]=F(1,2**r)
    states=list(product(product(range(M),repeat=r),signs))
    def column(state):
        w,h=state; a=defaultdict(F); a[0]=F(1)
        a[ff[w[:-1],h[:-1]]]+=1; a[ff[w[1:],h[1:]]]-=1
        a[pp[tuple(x%2 for x in w)]]+=1; a[gg[w[:-1]]]+=1
        for cs in signs:
            z=tuple((x+y if e else (x-y)*(1 if u else -1))%M for x,y,e,u in zip(w,w[1:],cs,h))
            a[gg[z]]-=p**sum(cs)*(1-p)**(r-1-sum(cs))
        return {i:v for i,v in a.items() if v}
    return states,b,column

def solve_support(cols,b):
    # Exact row elimination on prescribed support; no LP solver or tolerance.
    n=len(cols)
    rows=[[F(c.get(i,0)) for c in cols]+[F(v)] for i,v in enumerate(b)]
    piv=0
    for j in range(n):
        u=next((u for u in range(piv,len(rows)) if rows[u][j]),None)
        assert u is not None, 'support not full column rank'
        rows[piv],rows[u]=rows[u],rows[piv]
        row=rows[piv]; a=row[j]
        for k in range(j,n+1): row[k]/=a
        for u in range(len(rows)):
            if u==piv: continue
            a=rows[u][j]
            if a:
                for k in range(j,n+1): rows[u][k]-=a*row[k]
        piv+=1
    assert all(not any(row) for row in rows[n:]), 'inconsistent support'
    x=[rows[j][-1] for j in range(n)]
    assert all(v>=0 for v in x)
    assert all(sum(c.get(i,0)*v for c,v in zip(cols,x))==rhs for i,rhs in enumerate(b))
    return x

def audit_lp():
    w,b,col=model(6,3,P); y={i:F(v) for i,v in DUAL_6_3.items()}
    for a in w:
        assert sum(y.get(i,0)*v for i,v in col(a).items())<=int(a[0]==3)
    value=sum(y.get(i,0)*v for i,v in enumerate(b))
    assert value==F(1,400)
    print('mod 6 width 3 dual:',value,'PASS',len(w),'columns')
    w,b,col=model(18,3,P)
    words=[w[i] for i in SUPPORT_18_3]
    assert len(set(words))==111 and all(9 not in a for a in words)
    x=solve_support([col(a) for a in words],b)
    assert sum(x)==1
    print('mod 18 width 3 exact primal D2=0: PASS',len(x),'support,',len(b),'equations')

def audit_oriented():
    states,b,col=oriented_model(18,3,P)
    selected=[states[i] for i in ORIENTED_SUPPORT_18_3]
    assert len(set(selected))==196 and all(9 not in w for w,h in selected)
    x=solve_support([col(a) for a in selected],b)
    assert sum(x)==1
    print('mod 18 width 3 full-residue/comparison exact primal D2=0: PASS',len(x),'support,',len(b),'equations')

def audit_haar():
    # Haar image under every fixed sign pattern is uniform on finite words.
    count=0
    for M,r in [(3,4),(6,3),(9,3),(18,2),(54,2)]:
        for cs in product((0,1),repeat=r-1):
            counts=defaultdict(int)
            for w in product(range(M),repeat=r):
                z=tuple((x+y if e else x-y)%M for x,y,e in zip(w,w[1:],cs))
                counts[z]+=1;count+=1
            assert len(counts)==M**(r-1) and set(counts.values())=={M}
    print('signed Haar:',count,'word/sign cases PASS')

def audit_ring_bound():
    # OR(t) then collapse: failure density <= 2/(t+2), no probability assumptions.
    count=0
    for n in range(1,11):
        for w in product((0,1),repeat=n):
            for t in range(n+1):
                z=[any(w[(i+j)%n] for j in range(t+1)) for i in range(n)]
                bad=sum(z[i]!=z[(i+1)%n] for i in range(n))
                assert bad*(t+2)<=2*n;count+=1
    print('OR boundary bound:',count,'cyclic cases PASS')

def audit_fold():
    count=0
    for M in (3,6,9,18,27,54):
        for a,b in product(range(2*M),repeat=2):
            assert fold(abs(a-b),M)==fold(a-b,M)
            if M%2:
                same=fold(a,M)==fold(b,M)
                zeros=int((a+b)%M==0)+int((a-b)%M==0)
                assert zeros==(2 if a%M==b%M==0 else int(same))
            count+=1
    print('fold/sign and divisibility:',count,'cases PASS')

if __name__=='__main__':
    audit_lp(); audit_oriented(); audit_haar(); audit_ring_bound(); audit_fold()
