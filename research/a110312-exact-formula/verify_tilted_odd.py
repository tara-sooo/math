#!/usr/bin/env python3
"""Reproduce tilted odd-ribbon geometry. Quarter-edge pairing identities use exact
integer indices and quarter lengths. The independent shoelace/sign diagnostics
use floating point; proofs of universal identities and inequalities are in text."""
import argparse, cmath, math
def area(P):
    return abs(sum((z.conjugate()*q).imag for z,q in zip(P,P[1:]+P[:1]))/2)
def path(seq):
    z=0j; out=[z]
    for q in seq:
        z+=q;out.append(z)
    return out
def trimword(t, ep):
    D=[(j,4) for j in range(t,2,-1)]
    D[0]=(t,4-ep)
    D[-1]=(3,D[-1][1]-1)
    return [(k,q) for k,q in D if q]
def combine(word):
    D=[]
    for k,q in word:
        if D and D[-1][0]==k:D[-1]=(k,D[-1][1]+q)
        else:D.append((k,q))
    return D
def go(n):
    m=n//2;u=math.pi/n;d=2*math.sin(u)
    v=lambda k: d*cmath.exp(1j*(2*k-3)*u)
    a,b,c=v(1),v(2),v(3);w=(a+b).real;theta=-u/2
    VU=cmath.exp(1j*theta);W=(w/2)*VU
    gg=lambda z:(z/VU).imag;xx=lambda z:(z/VU).real
    ep=2 if m%2 else 4
    al=ep/4;la=.25;kmin=3 if m%2 else 4
    coords=path([v(k) for k in range(1,m+1)])+path([v(k) for k in range(m,0,-1)])[-2:0:-1]
    srcArea=area(coords); agg=0.;Npair=Nsingle=0;words={}
    for t in range(kmin,m+1,2):
        C=path([v(j) for j in range(t,2,-1)]);V=C[-1];E=w+V
        D=lambda j:w*math.sin(u/2)/gg(v(j))
        A=al*v(t);A2=w+(al-D(t))*v(t)
        B=V-la*c;B2=w+V-(la+D(3))*c
        assert 0<D(t)<math.pi/7 and 0<D(3)<math.pi/7
        assert 0<(al-D(t))<=1 and 0<la+D(3)<1
        assert abs(gg(A)-gg(A2))<2e-13 and abs(gg(B)-gg(B2))<2e-13
        assert gg(A)<gg(B) and xx(A2-A)>6*w/7 and xx(B2-B)>6*w/7
        lmid=[A]+[z for z in C[1:-1] if gg(A)+1e-14 < gg(z) < gg(B)-1e-14]+[B]
        rmid=[A2]+[w+z for z in C[1:-1] if gg(A2)+1e-14 < gg(w+z) < gg(B2)-1e-14]+[B2]
        P=lmid+[z+W for z in lmid[::-1]]
        lower=[0j,a,w,A2,A]
        top=[B,B2,E,V+b,V]
        right=[z+W for z in lmid]+rmid[::-1]
        KK=[0j,a,w]+[w+z for z in C[1:]]+[V+b,V]+C[-2:0:-1]
        pieces=[area(Z) for Z in (lower,top,right,P)]
        assert min(pieces)>0 and abs(sum(pieces)-area(KK))<1e-12
        agg+=sum(pieces);words[t]=trimword(t,ep)
    if m%2==0:agg+=abs((v(1).conjugate()*v(2)).imag)
    assert abs(srcArea-agg)<1e-11
    for t,tail in words.items():
        s=m+(3 if m%2 else 4)-t
        if s<t:continue
        if s==t:Nsingle+=1;continue
        lead=[(m+3-k,q) for k,q in words[s][::-1]]
        got=combine(lead+tail)
        want=[(k,3 if k in (3,m) else 4) for k in range(m,2,-1)]
        assert got==want
        for k in range(3,m+1):
            assert abs(-cmath.exp(2j*theta)*v(k).conjugate()-v(m+3-k))<1e-12
        Npair+=1
    assert len(words)==2*Npair+Nsingle
    return len(words),Npair,Nsingle
if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('--max',type=int,default=111);a=p.parse_args()
    stats=[go(n) for n in range(9,a.max+1,2)]
    print('integer word identities and numerical geometry checks passed:',len(stats),'odd regular polygons;',*(v for v in sum(([sum(x[j] for x in stats),s] for j,s in enumerate(('peelings;','pairs;','singletons'))),[])))

