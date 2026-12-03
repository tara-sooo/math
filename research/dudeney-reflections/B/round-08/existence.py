"""Exact examples for finite convex dissections by elementary shears.
The paper existence proof covers real coefficients; this tests rational examples.
"""
from overlay import *
from math import floor,ceil

def add(a,b):return tuple(x+y for x,y in zip(a,b))
def scale(a,r):return tuple(x*r for x in a)
def shift(P,t):return [add(x,t) for x in P]
def para(u,v):return ccw([pt(0,0),u,add(u,v),v])
def intersect(P,Qp):
    for a,b in edges(Qp):
        x,y=sub(b,a);L=(-y,x,y*a[0]-x*a[1]);P=clip(P,L,1)
        if not P:break
    return P

def audit_partition(parts,K):
    assert all(area2(P)>0 and all(inside(x,K) for x in P) for P in parts)
    assert sum(map(area2,parts))==area2(K)
    assert all(not intersect(P,Qp) for i,P in enumerate(parts) for Qp in parts[:i])

def shear(u,v,z):
    # Q target in old basis. Its integer strip pieces translate back to P.
    q=[pt(0,0),pt(1,0),pt(1+z,1),pt(z,1)]
    lift=lambda p:add(scale(u,p[0]),scale(v,p[1]))
    ans=[]
    for j in range(floor(min(0,z)),ceil(max(1,1+z))):
        C=clip(q,(1,0,-j),1)
        if C:C=clip(C,(1,0,-j-1),-1)
        if not C:continue
        T=ccw([lift(x) for x in C]);d=scale(u,j);P=shift(T,scale(d,-1))
        ans.append((P,T,d))
    audit_partition([P for P,T,d in ans],para(u,v))
    audit_partition([T for P,T,d in ans],para(u,add(v,scale(u,z))))
    return ans

def compose(A,B):
    out=[]
    for P,Qp,d in A:
        for R,S,e in B:
            C=intersect(Qp,R)
            if C:out.append((shift(C,scale(d,-1)),shift(C,e),add(d,e)))
    return out

def to_square(u,v):
    # Inputs have area one, first vector is horizontal and upward orientation.
    assert u[1]==0 and u[0]>0 and cross(u,v)==1
    orig=para(u,v);pieces=[(orig,orig,pt(0,0))];sizes=[]
    skew=-v[0]/u[0]
    t=1/u[0]
    for axis,z in [('U',skew),('U',t-1),('L',Q(1)),('U',1/t-1),('L',-t)]:
        if axis=='U':
            S=shear(u,v,z);v=add(v,scale(u,z))
        else:
            S=shear(v,u,z);u=add(u,scale(v,z))
        pieces=compose(pieces,S);sizes.append(len(pieces))
        audit_partition([P for P,T,d in pieces],orig)
        audit_partition([T for P,T,d in pieces],para(u,v))
        assert all(shift(P,d)==T for P,T,d in pieces)
    assert u==pt(1,0) and v==pt(0,1)
    print('shear composition',sizes,'pieces; exact final square')

def triangle_example():
    A=pt(0,0);u=pt(2,0);v=pt(1,1);mid=scale(add(u,v),Q(1,2));hv=scale(v,Q(1,2))
    P1=[A,u,mid,hv];P2=[hv,mid,v]
    S2=[sub(add(u,v),p) for p in P2]
    audit_partition([P1,P2],[A,u,v]);audit_partition([P1,S2],para(u,hv))
    print('triangle to parallelogram: two exact convex pieces')

if __name__=='__main__':
    triangle_example()
    for u,v in [(pt(2,0),pt(Q(3,2),Q(1,2))),(pt(Q(1,3),0),pt(0,3)),(pt(1,0),pt(-2,1))]:
        to_square(u,v)
