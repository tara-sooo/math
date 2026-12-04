#!/usr/bin/env python3
"""Independent C2 lens fixture enumeration and metric/angle transfer checks.

Pruefer multiset enumeration of five-leaf trees, then root insertion,
using exact tree-cut corner deficits and separately reconstructed flag lanes.
No archived tree generator is executed.
"""
import hashlib, io, json, sys, urllib.request, zipfile
from pathlib import Path
from collections import Counter, defaultdict
from fractions import Fraction as Q
from itertools import permutations
from audit_c2_relaxed import E, TL,SL,TR,SR,w_orders,URL,MD5
ENTRY="sources/research/coordinator_c2_b52_transfer_crosswalk_20261202_0423.json"
CORNERS=TL|SL;ROOTS=TR|SR;BR={12,13,14}
def target(v):return int(v>=6 and v!=14)
def omega(v):return 2 if v in TL else 3 if v in SL else 6 if v in ROOTS else 12
def edge(a,b):return tuple(sorted((a,b)))
def canon(es):return tuple(sorted(edge(*e) for e in es))
def path(es,a,b):
    todo=[(a,)];seen={a}
    for p in todo:
        u=p[-1]
        if u==b:return p
        for e in es:
            if u in e:
                v=e[0]^e[1]^u
                if v not in seen:seen.add(v);todo.append(p+(v,))
    raise ValueError("disconnected tree")
def prufer(leaves):
    # A tree degree d appears d-1 times in its Pruefer sequence.
    # Leaves are absent, each of the three branch labels appears twice.
    for code in sorted(set(permutations((12,12,13,13,14,14)))):
        deg=Counter(code);nodes=set(leaves)|BR
        es=[]
        for v in code:
            u=min(x for x in nodes if not deg[x]);es.append(edge(u,v));nodes.remove(u);deg[v]-=1
        es.append(tuple(sorted(nodes)))
        yield canon(es)
def charts(m,b):
    # Reconstruct observed contour and the individual link IDs.
    links=[];adj=defaultdict(list)
    for i,(e,f) in enumerate(m):
        for j in range(2):
            u,v=E[e][j],E[f][j^((b>>i)&1)]
            idx=len(links);links.append((u,v,i,e,f))
            adj[u].append((v,idx,e));adj[v].append((u,idx,f))
    seen=set();cs=[]
    for a in range(12):
        if a in seen:continue
        u=a;last=-1;vs=[];ar=[]
        while True:
            assert u not in seen
            seen.add(u);vs.append(u)
            v,i,e=next(x for x in adj[u] if x[1]!=last);ar.append((i,e));last=i;u=v
            if u==a:break
        cs.append((vs,ar))
    assert len(cs)==2
    Y=next(c for c in cs if TL<=set(c[0]));W=next(c for c in cs if c!=Y)
    return links,Y,W
def solve(m):
    sides=((0,1),(2,3),(4,5),(6,),(7,8),(9,),(10,11))
    a=[[Q(sum(e in s for e in p)) for p in m]+[Q(2 if i<3 else 0),Q(0 if i<3 else 1)] for i,s in enumerate(sides)]
    piv=[];k=0
    for j in range(6):
        q=next((i for i in range(k,7) if a[i][j]),None)
        if q is None:continue
        a[k],a[q]=a[q],a[k];x=a[k][j];a[k]=[v/x for v in a[k]]
        for i in range(7):
            if i!=k and a[i][j]:
                x=a[i][j];a[i]=[v-x*w for v,w in zip(a[i],a[k])]
        piv.append(j);k+=1
    assert k==5 and all(not any(r) for r in a[k:])
    f=next(i for i in range(6) if i not in piv)
    out=[None]*6;out[f]=(Q(1),Q(0),Q(0))
    for i,j in enumerate(piv):out[j]=(-a[i][f],a[i][6],a[i][7])
    return [out[next(i for i,p in enumerate(m) if e in p)] for e in range(12)]
def compose(a,b):return a[0]*b[0],a[0]*b[1]+a[1],a[0]*b[2]+a[2]
SAMPLE=[[0,1],[2,4],[3,6],[5,9],[7,10],[8,11]]
LENS=solve(SAMPLE)
SRAYS={1:(1,7),3:(3,7),5:(3,8),8:(1,0),11:(3,2)}
def tree_fixtures(m,b):
    links,(vs,ar),(wv,wa)=charts(m,b)
    leaves=set(vs)&CORNERS;yr=sorted(set(vs)&ROOTS)
    assert len(leaves)==5
    gaps=[];which={}
    for a in sorted(leaves):
        i=vs.index(a);g=[a];ls=[]
        while True:
            ls.append(ar[i]);i=(i+1)%len(vs);g.append(vs[i])
            if vs[i] in leaves:break
        gi=len(gaps)
        for v in g[1:-1]:which[v]=gi
        gaps.append((g,ls))
    # W ordered-path check, extract the unique through link at each root.
    ws=w_orders(wv,[(u,v) for u,v,*_ in links])
    wr=[]
    for order in ws:
        rays={}
        for i,v in enumerate(order[1:-1],1):
            cross=[j for j,(u,w,*_) in enumerate(links) if u in order and min(order.index(u),order.index(w))<i<max(order.index(u),order.index(w))]
            assert len(cross)==1;rays[v]=(3,links[cross[0]][2])
        wr.append((min(tuple(order),tuple(reversed(order))),rays))
    out=[]
    def evaluate(es):
        paths=[path(es,g[0],g[-1]) for g,_ in gaps]
        if any([v for v in p if v in leaves or which.get(v)==i]!=g for i,(p,(g,_)) in enumerate(zip(paths,gaps))):return
        lanes=defaultdict(list);turns=Counter()
        for i,(p,(g,ls)) in enumerate(zip(paths,gaps)):
            j=0
            for k,(u,v) in enumerate(zip(p,p[1:])):
                if k and which.get(u)==i:j+=1
                lanes[edge(u,v)].append((i,ls[j][0]))
                if k and u in BR:turns[(u,edge(p[k-1],v))]+=1
        if any(len(lanes[e])!=2 or lanes[e][0][0]==lanes[e][1][0] for e in es) or len(turns)!=9 or any(x!=1 for x in turns.values()):return
        deg=Counter(x for e in es for x in e);weights={v:(1-2*target(v))*(6*d-omega(v)) for v,d in deg.items()}
        angles={}
        for a,b in es:
            for u,v in ((a,b),(b,a)):
                comp={v};todo=[v]
                for x in todo:
                    for e in es:
                        if e==edge(u,v) or x not in e:continue
                        y=e[0]^e[1]^x
                        if y not in comp:comp.add(y);todo.append(y)
                # Signed deficit cancellation within the cut subtree.
                angles[u,v]=6+(1-2*target(u))*sum(weights[x] for x in comp)
        if any(not 0<x<12 for x in angles.values()):return
        assert all(sum(a for (u,v),a in angles.items() if u==w)==omega(w) for w in deg)
        rays={}
        for v in yr:
            i=which[v];p=paths[i];g,ls=gaps[i];j=g.index(v);k=p.index(v)
            u,w=p[k-1],p[k+1]
            side=w if ls[j][1]==v else u
            other=u if side==w else w
            a=next(l for l in lanes[edge(v,side)] if l[0]!=i)
            b=next(l for l in lanes[edge(v,other)] if l[0]!=i)
            assert links[a[1]][2]==links[b[1]][2]
            rays[v]=(angles[v,side],links[a[1]][2])
        for order,r in wr:out.append((order,es,r|rays,angles,lanes))
    def insert(es,i):
        if i==len(yr):evaluate(es);return
        v=yr[i];g=gaps[which[v]][0];p=path(es,g[0],g[-1])
        for a,b in zip(p,p[1:]):
            old=edge(a,b);insert(canon([e for e in es if e!=old]+[edge(a,v),edge(v,b)]),i+1)
    for es in prufer(leaves):
        # In the base tree each edge must be traversed exactly twice by the
        # five observed leaf gaps (roots do not alter this property).
        use=Counter(e for g,_ in gaps for e in map(lambda ab:edge(*ab),zip(path(es,g[0],g[-1]),path(es,g[0],g[-1])[1:])))
        if any(use[e]!=2 for e in es):continue
        insert(es,0)
    assert len({(x[0],x[1]) for x in out})==len(out)
    return out,links
def transfer(m,lens,rays,w):
    ts,ss,z,k=w["ts"],w["ss"],w["z"],w["k"]
    def V(i):return (ts*i+2*k)%6 if i<6 else 6+(ss*(i-6)+z+(ss==-1))%6
    def D(i):return (ts*i+2*k-(ts==-1))%6 if i<6 else 6+(ss*(i-6)+z)%6
    b=w["param"];param=tuple(Q(x,b[3]) for x in b[:3])
    if not param[0]:return False
    if any(set(map(V,E[i]))!=set(E[D(i)]) or lens[i]!=compose(LENS[D(i)],param) for i in range(12)):return False
    for v,(angle,j) in rays.items():
        if V(v) not in SRAYS:return False
        a,e=SRAYS[V(v)]
        if a!=(angle if (ts if v<6 else ss)==1 else 6-angle):return False
        if any(LENS[D(i)]!=LENS[e] for i in m[j]):return False
    return True
def audit(raw):
    assert hashlib.md5(raw).hexdigest()==MD5
    with zipfile.ZipFile(io.BytesIO(raw)) as z:rows=json.loads(z.read(ENTRY))["keys"]
    seen=set();stats=Counter()
    for r in rows:
        m=r["m"];b=r["b"];name=r["t"]+r["k"]
        key=(name,tuple(map(tuple,m)),b);assert key not in seen;seen.add(key)
        fs,links=tree_fixtures(m,b);lens=solve(m);stats["keys"]+=1
        if r["covered"]:
            assert len(fs)==len(r["witnesses"])==4
            # Each actual fixture must admit at least one verified transfer.
            for w,es,rays,ang,lanes in fs:
                assert any(transfer(m,lens,rays,x) for x in r["witnesses"] if x),(name,b,m,rays)
                stats["transferred"]+=1
        else:
            assert len(fs)==10
            for w,es,rays,ang,lanes in fs:
                if any(a==6 for (u,v),a in ang.items() if u in BR):stats["flat"]+=1;continue
                if name=="D1A4":
                    assert any(a>6 for (u,v),a in ang.items() if u==14)
                    stats["wrong_T"]+=1;continue
                assert name=="D3A6" and len(w)==3
                v=w[1];a,j=rays[v];assert a==3 and set(m[j])=={6,9}
                assert lens[v]==lens[(v+5)%6]==(0,1,0)
                # The W and Y endpoint links must be the distinct two links
                # of the same length-a full-side pair.
                ids=[i for i,x in enumerate(links) if x[2]==j]
                assert len(ids)==2
                wid=next(i for i in ids if links[i][0] in w);yid=next(i for i in ids if i!=wid)
                ok=False
                for (u,t),a in ang.items():
                    if u not in (12,13) or a not in (3,9):continue
                    lane=lanes[edge(u,t)]
                    if yid not in [x[1] for x in lane]:continue
                    other=next(x[1] for x in lane if x[1]!=yid)
                    if lens[m[links[other][2]][0]]==(0,-1,1):ok=True
                assert ok
                stats["star"]+=1
    assert stats=={"keys":72,"transferred":192,"flat":96,"wrong_T":72,"star":72},stats
    return {"scope":"C2 lens full reduced-tree fixture enumeration and affine metric/angle transfer; star cut flags and strict point-set terminal; physical W and tree entrance required",
            "archive_md5":MD5,**stats}
if __name__=="__main__":
    raw=Path(sys.argv[1]).read_bytes() if len(sys.argv)>1 else urllib.request.urlopen(URL,timeout=45).read()
    print(json.dumps(audit(raw),indent=2))
