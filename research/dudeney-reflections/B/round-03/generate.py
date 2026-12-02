#!/usr/bin/env python3
"""B3 exact generator. Usage: python generate.py 1|2 > input.txt.
All lengths and angles here are discrete combinatorial data; no word cutoff.
"""
from itertools import permutations, combinations, combinations_with_replacement
import sys

def check_layouts():
    # Corners have even cyclic positions. Side-interior roots use odd positions;
    # repeated side index denotes two distinct ordered roots, not coincident points.
    survivors=[]
    for split in combinations(range(0,8,2),2):
        for roots in combinations_with_replacement(range(1,8,2),2):
            z=sorted(split+roots)
            for middle in (0,1):
                owner=[0 if i%2==middle else (1 if i==1-middle else 2) for i in range(4)]
                corners=[set() for _ in range(3)]
                for i,x in enumerate(z):
                    y=z[(i+1)%4]+(8 if i==3 else 0)
                    for k in range(0,16,2):
                        if x<=k<=y:corners[owner[i]].add(k%8)
                if all(len(c)==2 and max(c)-min(c) in (2,6) for c in corners):
                    survivors.append((split,roots,middle))
    assert len(survivors)==8
    for split,roots,middle in survivors:
        shifts=[k for k in range(0,8,2) if sorted((x-k)%8 for x in split)==[0,2]]
        assert len(shifts)==1
        assert sorted((x-shifts[0])%8 for x in roots) in ([5,5],[3,7])
    return survivors

def generate(layout):
    # Vertex, side-row of following exterior interval, sector owners from incoming
    # exterior ray to outgoing exterior ray. The checker does not constrain owners:
    # all possible sector assignments and common flag exchanges are retained.
    T=[('t0',0,[0]),('q',0,[0,2,1]),('t1',1,[1]),('u',1,[1,2]),('t2',2,[2]),('v',2,[2,0])]
    if layout==1:
        S=[('c0',3,[2,0]),('c1',4,[0,1]),('c2',5,[1]),('r',5,[1,0]),('s',5,[0,2]),('c3',6,[2])]
    else:
        S=[('c0',3,[0,1]),('c1',4,[1,0]),('r',4,[0,2]),('c2',5,[2]),('c3',6,[2]),('s',6,[2,0])]
    V={v:owners for v,row,owners in T+S}; slot={}; local={}; boundary=[]
    for place in (T,S):
        for v,_,owners in place:
            for i in range(len(owners)):slot[v,i]=len(slot)
        for v,_,owners in place:
            for i in range(len(owners)-1):
                a,b=2*slot[v,i]+1,2*slot[v,i+1];local[a]=b;local[b]=a
        for j,(v,r,owners) in enumerate(place):
            w,_,_=place[(j+1)%len(place)]
            boundary.append((2*slot[v,len(owners)-1]+1,2*slot[w,0],r))
    def skeletons():
        leaves=['t0','t1','t2'];ss=['c0','c1','r','s'];tt=['u','v']
        # Y uses three S degree-2 vertices, no T degree-2 vertex.
        for a in permutations(ss,3):
            if not {'c0','c1'}<=set(a):continue
            rem=next(x for x in ss if x not in a);Y=[[t,m,'q'] for t,m in zip(leaves,a)]
            for p,w in permutations(tt):
                yield Y+[['c2',p,rem,w,'c3']]
                yield Y+[['c2',p,'c3'],[w,rem,w]]
        # Y uses four S degree-2 vertices and one T degree-2 vertex.
        for p,w in permutations(tt):
            for i in range(3):
                for a in permutations(ss):
                    Y=[];k=0
                    for j,t in enumerate(leaves):
                        if i==j:Y.append([t,a[k],p,a[k+1],'q']);k+=2
                        else:Y.append([t,a[k],'q']);k+=1
                    if any('c0' in z and 'c1' in z for z in Y):continue
                    yield Y+[['c2',w,'c3']]
    def angles(paths):
        vals=[]
        for path in paths:
            # A marked cycle has two ordinary roots, arbitrary complementary
            # convex angles. Choosing 3 represents its combinatorial skeleton.
            x=2 if path[0].startswith('t') else 3
            for i,(u,v) in enumerate(zip(path,path[1:])):
                if not 0<x<6:return None
                vals.append((u,v,x))
                if i+1<len(path)-1:x=(3 if v in ('c0','c1') else 6)-x
            if path[-1]=='c3' and x!=3:return None
        if sum(x for u,v,x in vals if v=='q')!=6:return None
        return vals
    ss=[a for p in skeletons() if (a:=angles(p)) is not None]
    assert len(ss)==168 and all(len(a)==10 for a in ss)
    vertices=list(V)
    print(len(V),len(slot),len(boundary),len(ss))
    for v in V:print(len(V[v]),*(slot[v,i] for i in range(len(V[v]))))
    print(*(local.get(i,-1) for i in range(2*len(slot))))
    for a,b,r in boundary:print(a,b,r)
    for a in ss:
        print(len(a))
        for u,v,x in a:print(vertices.index(u),vertices.index(v),x)

if __name__=='__main__':
    check_layouts()
    layout=int(sys.argv[1]);assert layout in (1,2);generate(layout)
