"""Exact rational examples for B8's conforming convex refinement + parity proof.
Not a proof of the geometric extraction for real coordinates or Lean code.
Run: python3 overlay.py
"""
from fractions import Fraction as Q
from collections import defaultdict, Counter
from itertools import product
from math import gcd, lcm

def pt(x,y):return (Q(x),Q(y))
def sub(a,b):return (a[0]-b[0],a[1]-b[1])
def cross(a,b):return a[0]*b[1]-a[1]*b[0]
def det(a,b,c):return cross(sub(b,a),sub(c,a))
def edges(poly):return list(zip(poly,poly[1:]+poly[:1]))
def edge(a,b):assert a!=b;return tuple(sorted((a,b)))
def area2(poly):return sum(cross(a,b) for a,b in edges(poly))
def line(a,b):
    x,y=sub(b,a);v=(-y,x,y*a[0]-x*a[1]);den=lcm(*(z.denominator for z in v));w=tuple(int(z*den) for z in v)
    g=gcd(*w);w=tuple(z//g for z in w)
    return w if next(z for z in w if z)>0 else tuple(-z for z in w)
def value(L,a):return L[0]*a[0]+L[1]*a[1]+L[2]
def clip(poly,L,s):
    out=[]
    def push(x):
        if not out or out[-1]!=x:out.append(x)
    for a,b in edges(poly):
        x,y=s*value(L,a),s*value(L,b)
        if x>=0:push(a)
        if x*y<0:push(tuple((x*b[i]-y*a[i])/(x-y) for i in range(2)))
    if len(out)>1 and out[0]==out[-1]:out.pop()
    return out if len(out)>=3 and area2(out)>0 else []
def mean(ps):return tuple(sum(p[i] for p in ps)/len(ps) for i in range(2))
def inside(p,t):return all(det(a,b,p)>=0 for a,b in edges(t))
def ccw(t):return t if area2(t)>0 else t[::-1]
def mesh(target,owner_triangles):
    assert area2(target)>0
    owners=[[ccw(t) for t in ts if area2(t)] for ts in owner_triangles]
    owners=[ts for ts in owners if ts]
    # All support lines, not just finite input segments. Degenerate triangles omitted.
    lines={line(a,b) for ts in owners for t in ts for a,b in edges(t)}
    cells=[target]
    for L in sorted(lines):
        cells=[c for p in cells for s in (-1,1) if (c:=clip(p,L,s))]
        # Invariant for convex cells, including collinear boundary marks.
        E={edge(a,b) for p in cells for a,b in edges(p)};V={v for e in E for v in e}
        assert len(E)+1==len(V)+len(cells)
    tris=[];lab=[]
    for c in cells:
        o=mean(c);os=[i for i,ts in enumerate(owners) if any(inside(o,t) for t in ts)]
        assert len(os)==1,('invalid coverage',os)
        for a,b in edges(c):
            t=[o,a,b];assert area2(t)>0;tris.append(t);lab.append(os[0])
    assert sum(map(area2,tris))==area2(target)
    return tris,lab,len(owners)
def reachable(start,adj,allowed):
    seen={start};stack=[start]
    while stack:
        for j in adj[stack.pop()]:
            if j in allowed and j not in seen:seen.add(j);stack.append(j)
    return seen
def rank(vs):
    piv={}
    for x in vs:
        while x:
            i=x.bit_length()-1
            if i in piv:x^=piv[i]
            else:piv[i]=x;break
    return len(piv)
def graph_counts(es):
    vs={v for e in es for v in e};adj=defaultdict(set)
    for a,b in es:adj[a].add(b);adj[b].add(a)
    c=0;un=set(vs)
    while un:
        c+=1;un-=reachable(next(iter(un)),adj,un)
    return len(vs),len(es),c

def audit(target,owner_triangles):
    ts,lab,k=mesh(target,owner_triangles)
    return audit_mesh(target,ts,lab,k)
def audit_mesh(target,ts,lab,k,return_corners=False):
    N=len(ts);inc=defaultdict(list)
    for i,t in enumerate(ts):
        for a,b in edges(t):inc[edge(a,b)].append(i)
    assert all(len(z) in (1,2) for z in inc.values())
    for e,z in inc.items():
        if len(z)==1:z.append(N) # exterior label
    adj=defaultdict(set);lab=lab+[-1];E=list(inc);V,ne,c=graph_counts(E)
    assert c==1 and ne+1==V+N
    for a,b in inc.values():adj[a].add(b);adj[b].add(a)
    assert len(reachable(N,adj,set(range(N+1))))==N+1
    masks=[0]*N
    for j,z in enumerate(inc.values()):
        for i in z:
            if i<N:masks[i]|=1<<j
    assert rank(masks)==N==ne-V+1 # boundary masks span even edge subsets
    pm=[0]*k
    for i,x in enumerate(masks):pm[lab[i]]^=x
    assert rank(pm)==k
    # Reject models failing required open-domain connectivity: necessary condition.
    for i in range(k):
        own={j for j,v in enumerate(lab) if v==i};other=set(range(N+1))-own
        if reachable(next(iter(own)),adj,own)!=own:return 'disconnected owner'
        if reachable(N,adj,other)!=other:return 'disconnected complement'
    # Every owner boundary has cycle rank one and is a single cycle.
    for m in pm:
        es=[e for j,e in enumerate(E) if m>>j&1];v,l,c=graph_counts(es)
        deg=Counter(x for e in es for x in e)
        assert all(d==2 for d in deg.values()) and c==1 and v==l
    cuts=[e for e,z in inc.items() if lab[z[0]]!=lab[z[1]]]
    v,l,c=graph_counts(cuts);assert c==1 and l+1==v+k
    # Target boundary test using support lines; all actual cut edges retained.
    border={edge(a,b) for a,b in E if N in inc[edge(a,b)]};bv={x for e in border for x in e}
    deg=Counter(x for e in cuts for x in e);resource=sum(d-2 for d in deg.values())
    root={x for x in bv if deg[x]>2};r=sum(deg[x]-2 for x in root);I=sum(d-2 for x,d in deg.items() if x not in bv)
    assert resource==r+I==2*(k-1)
    if k>=2:assert len(root)>=2
    # Compute exact local convex/reflex/flat counts for each owner boundary.
    cc=0;F=0;C=0;B=len(root-set(target))
    # CCW owner-edge orientation taken from the incident triangle.
    oriented=defaultdict(list)
    for i,t in enumerate(ts):
        for a,b in edges(t):
            j=next(j for j in inc[edge(a,b)] if j!=i)
            if lab[j]!=lab[i]:oriented[lab[i]].append((a,b))
    turns=defaultdict(list);corners={i:{} for i in range(k)}
    for i,es in oriented.items():
        prev={b:a for a,b in es};nxt=dict(es);assert len(prev)==len(nxt)==len(es)
        for x in prev:
            s=det(prev[x],x,nxt[x]);sg=(s>0)-(s<0);cc+=sg;turns[x].append(sg)
            if sg:corners[i][x]=sg
    for x,d in deg.items():
        if x in bv:continue
        if d>=3:
            assert len(turns[x])==d and sum(s<=0 for s in turns[x])<=1
            F+=sum(s==0 for s in turns[x]);C+=all(s>0 for s in turns[x])
    assert cc==len(target)+resource+B+2*C+F
    out=dict(k=k,triangles=N,V=V,E=ne,cut_V=v,cut_E=l,J=len(root),B=B,I=I,C=C,F=F,cc=cc)
    if return_corners:return out,corners,turns,root,deg,bv
    return out

def rect(x0,y0,x1,y1,flip=False):
    a,b,c,d=pt(x0,y0),pt(x1,y0),pt(x1,y1),pt(x0,y1)
    return [[a,b,d],[b,c,d]] if flip else [[a,b,c],[a,c,d]]
def main():
    target=[pt(0,0),pt(4,0),pt(4,4),pt(0,4)]
    cases={
        'one owner with overlapping triangulations':[rect(0,0,4,4)+rect(0,0,4,4,True)],
        'nonconforming T junction':[rect(0,0,2,4),rect(2,0,4,1),rect(2,1,4,4,True)],
        'four-way junction':[rect(0,0,2,2),rect(2,0,4,2),rect(0,2,2,4),rect(2,2,4,4)],
        'interior reflex L':[rect(0,0,2,4)+rect(2,0,4,2),rect(2,2,4,4,True)],
        'strip with degenerate input and empty piece':[rect(0,0,1,4)+[[pt(0,0),pt(Q(1,2),1),pt(1,2)]],rect(1,0,4,4),[]],
        'hole (must reject)':[rect(0,0,4,1)+rect(0,3,4,4)+rect(0,1,1,3)+rect(3,1,4,3),rect(1,1,3,3)],
        'disconnected owner (must reject)':[rect(0,0,2,2)+rect(2,2,4,4),rect(0,2,2,4),rect(2,0,4,2)]}
    for name,z in cases.items():
        r=audit(target,z);print(name,':',r)
        assert isinstance(r,str)==('must reject' in name)
    # Single generic triangle target with a split corner and an open-side cut root.
    T=[pt(0,0),pt(4,0),pt(1,3)];m=pt(2,0)
    print('triangle split:',audit(T,[[[T[0],m,T[2]]],[[m,T[1],T[2]]]]))
    # Exhaust all surjective three-owner assignments on a fixed 8-face mesh.
    M=[pt(0,0),pt(2,0),pt(2,2),pt(0,2)]
    tris=sum((rect(x,y,x+1,y+1,bool((x+y)%2)) for x,y in product(range(2),repeat=2)),[])
    counts=Counter()
    for lab in product(range(3),repeat=len(tris)):
        if len(set(lab))<3:continue
        r=audit_mesh(M,tris,list(lab),3)
        counts[r if isinstance(r,str) else 'accepted']+=1
    print('All surjective 3-owner colorings of 8 triangles:',dict(sorted(counts.items())))
    assert sum(counts.values())==3**8-3*2**8+3
    vd_example(target)
def vd_example(target):
    # Three rectangles: one reflected, two translated. Both have an actual flat.
    P=[rect(0,0,2,4),rect(2,0,4,1),rect(2,1,4,4,True)]
    S=[rect(0,0,2,4),rect(2,3,4,4),rect(2,0,4,3,True)]
    maps=[lambda p:(p[0],4-p[1]),lambda p:(p[0],p[1]+3),lambda p:(p[0],p[1]-1)]
    records=[]
    for sets in (P,S):
        ts,lab,k=mesh(target,sets)
        records.append(audit_mesh(target,ts,lab,k,True))
    adj=defaultdict(list);flows=defaultdict(int);E=[]
    for i,d in records[0][1].items():
        for p,sg in d.items():
            q=maps[i](p);assert records[1][1][i][q]==sg
            x,y=(0,p),(1,q);E.append((x,y));adj[x].append(y);adj[y].append(x)
            # f = +/- 1/2 for orthogonal piece corners, use 2*f.
            flows[x]+=sg;flows[y]-=sg
        assert len(d)==len(records[1][1][i])
    unseen=set(adj);stats=[]
    while unseen:
        z=reachable(next(iter(unseen)),adj,unseen);unseen-=z
        assert sum(flows[v] for v in z)==0
        t,s,p,q,B,F=0,0,0,0,0,0
        for side,x in z:
            _,_,turns,roots,deg,bv=records[side]
            rr=deg[x]-2
            if x in bv:
                if x in target:
                    if side==0:t+=1
                    else:s+=1
                elif rr:B+=1
            elif deg[x]>=3:F+=sum(a==0 for a in turns[x])
            if side==0:p+=rr
            else:q+=rr
        e=sum(len(adj[v]) for v in z)//2;beta=e+1-len(z)
        assert beta>=0 and 2*p+t==2*q+s
        assert 2*beta+t+s+B+F==p+q+2
        if t+s==0:assert beta>=1
        stats.append((t,s,p,q,B,F,beta))
    print('Actual paired rectangular VD component records:',sorted(stats))
if __name__=='__main__':main()
