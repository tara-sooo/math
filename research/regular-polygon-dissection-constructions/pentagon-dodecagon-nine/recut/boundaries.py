"""Pass exact directed boundaries to a checker at a split prime."""
from geometry import *
from math import isqrt
from functools import lru_cache

def arrangement(ps):
    vs=list(dict.fromkeys(v for p in ps for v in p))
    f=[]
    for j,p in enumerate(ps):
        out=[]
        for x,y in edges(p):
            e=sub(y,x)
            l=dot(e,e)
            pts=[]
            for n,z in enumerate(vs):
                v=sub(z,x)
                if det(e,v):continue
                r=dot(e,v)
                if r.sign()>=0 and r<l:pts.append((r,n))
            pts.sort()
            assert pts and vs[pts[0][1]]==x
            assert all(pts[i][0]>pts[i-1][0] for i in range(1,len(pts)))
            out.extend(i for r,i in pts)
        f.append(tuple(out))
    return vs,f


@lru_cache(20000)
def real_corner(a,b,c):
    return bool(det(sub(b,a),sub(c,b)))


def boundary(vs,f,group):
    owner={}
    links={i:{i} for i in group}
    for i in group:
        for a,b in edges(f[i]):
            if (b,a) in owner:
                j=owner.pop((b,a))
                links[i].add(j)
                links[j].add(i)
            else:
                assert (a,b) not in owner
                owner[a,b]=i
    source=list(group)
    components=0
    while source:
        linked={source[0]}
        for _ in group:
            linked.update(set.union(*(links[j] for j in linked)))
        components+=1
        source=[x for x in source if x not in linked]
    while True:
        start=Counter(a for a,b in owner)
        end=Counter(b for a,b in owner)
        assert start==end
        prev={b:a for a,b in owner}
        nxt={a:b for a,b in owner}
        for b,n in start.items():
            if n!=1:continue
            a,c=prev[b],nxt[b]
            if real_corner(vs[a],vs[b],vs[c]):continue
            del owner[a,b],owner[b,c]
            assert (a,c) not in owner
            owner[a,c]=0
            break
        else:break
    return components,tuple((vs[a],vs[b]) for a,b in owner)


def components(net,group):
    i=next(i for i in group if all(boundary(*net,(i,j))[0]==2 for j in group if i!=j))
    return (boundary(*net,(i,))[1],boundary(*net,tuple(j for j in group if j!=i))[1])


def emit(prime,mode):
    assert 10000<prime<65536 and all(prime%k for k in range(2,isqrt(prime)+1))
    images=next(embeddings(prime))
    print(prime)
    counts=Counter()
    for row,keys in CASES.items():
        for j,key in enumerate(keys):
            data=cells(row,phase(row,key))
            for back,flip in product(range(2),repeat=2):
                aa,bb=variants(data,back,flip)
                a,b=arrangement(aa),arrangement(bb)
                for net,parent in [(a,pent),(b,D)]:
                    n,sides=boundary(*net,range(10))
                    assert n==1 and set(sides)==set(edges(ccw(parent)))
                for group in combinations(range(10),3):
                    r,u=boundary(*a,group)
                    s,v=boundary(*b,group)
                    counts[r,s]+=1
                    if max(r,s)>2:continue
                    if mode=='connected':
                        if max(r,s)!=1:continue
                        shapes=(u,v)
                    elif mode=='separate':
                        if max(r,s)!=2:continue
                        if r==2:shapes=(*components(a,group),v)
                        else:shapes=(*components(b,group),u)
                    else:raise ValueError(mode)
                    label=''.join(chr(65+i) for i in group)
                    print(f'{row}-{j}-{back}{flip}-{label}',r,s)
                    for ps in shapes:
                        print(len(ps),*(z.mod(prime,images) for edge in ps for t in edge for z in t))
    print('component counts',sorted(counts.items()),file=sys.stderr)


if __name__=='__main__':
    emit(int(sys.argv[1]),sys.argv[2])
