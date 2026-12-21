"""Exact finite certificate: natural cyclotomic vertex anchoring of triangle -> hexagon.

Use sibling square_dodecagon_three_to_two.py for Q(sqrt(3)) arithmetic.
No third-party packages or floating decisions.
"""
from itertools import product
from square_dodecagon_three_to_two import K, F, Z, U, R, H, A, k, add, sub, dot, edges

def prod(z,w):return z[0]*w[0]-z[1]*w[1], z[0]*w[1]+z[1]*w[0]
def bar(z):return z[0],-z[1]
roots=[(U,Z)]
for i in range(11):roots.append(prod(roots[-1],(A,H)))
assert prod(roots[-1],(A,H))==roots[0]
S=[prod(roots[4*i],(U,U)) for i in range(3)]
T=[roots[2*i] for i in range(6)]
polys=(tuple(edges(S)),tuple(edges(T)))
r=k(1,250)  # certified radius of every one/two-to-one probe below

def linear(k0,s,z):
    return prod(roots[k0%12],z if s==1 else bar(z))

def image(m,z,inv=False):
    i,j,k0,s=m
    if not inv:return add(T[j],linear(k0,s,sub(z,S[i])))
    return add(S[i],linear(-s*k0,s,sub(z,T[j])))

def tangent_ok(m):
    i,j,k0,s=m
    tight=[n for n,c in polys[1] if dot(n,T[j])==c]
    assert len(tight)==2
    return all(dot(n,linear(k0,s,sub(S[i1],S[i]))).sign()<=0
               for i1 in range(3) if i1!=i for n in tight)

def classify(tag,z):
    """+1 = contains closed radius-r ball, -1 = disjoint with strict linear barrier."""
    allin=True
    for n,c in polys[tag]:
        h=c-dot(n,z)
        far=(h*h-r*r*dot(n,n)).sign()>0
        if h.sign()<0 and far:return -1
        if h.sign()<=0 or not far:allin=False
    return 1 if allin else 0

probes=[
    (1,2,-5),(1,2,5),(1,-4,-3),(1,-4,3),(1,4,0),
    (0,1,2),(1,5,-1),(1,5,1),(0,2,0),(0,3,3),
    (0,2,-2),(0,-2,2),(1,-4,0)
]
if __name__=="__main__":
    # Target D6 acts transitively on its vertices, normalize first tip image to vertex 0.
    L=[[m for j in ([0] if i==0 else range(6)) for h in range(12)
          for s in (1,-1) for m in [(i,j,h,s)] if tangent_ok(m)] for i in range(3)]
    assert [len(a) for a in L]==[4,24,24]
    remain=set(product(*L));n0=len(remain);counts=[];dif={1:0,2:0}
    for tag,nx,ny in probes:
        z=(k(nx,6),k(ny,6));assert classify(tag,z)==1
        one={};cross={};nuke=set()
        for group in L:
            for m in group:
                w=image(m,z,inv=bool(tag))
                one[m]=classify(1-tag,w)
                if one[m]!=1:continue
                for other in (L[h] for h in range(3) if h!=m[0]):
                    for m2 in other:
                        cross[m,m2]=classify(tag,image(m2,w,inv=not bool(tag)))==-1
        for cfg in remain:
            if all(one[m]==-1 for m in cfg):
                nuke.add(cfg);dif[1]+=1;continue
            forced=[m for m in cfg if one[m]==1 and all(
                    cross[m,t] for t in cfg if t!=m)]
            if len(forced)>=2:
                x,y=(image(m,z,inv=bool(tag)) for m in forced[:2])
                dxy=sub(x,y);assert (dot(dxy,dxy)-4*r*r).sign()>0
                nuke.add(cfg);dif[2]+=1
        remain-=nuke;counts.append(len(nuke))
    assert n0==2304 and not remain
    print("tangent-compatible configurations:",n0)
    print("first successful probe counts:",counts)
    print("singleton / two-to-one:",dif[1],dif[2])
