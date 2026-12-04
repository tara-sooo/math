#!/usr/bin/env python3
"""Independent terminal review for C2 historical routes.
Input: actual replay JSON or same structure from pinned archived source.
All W orders and labelled five-leaf trees are enumerated, including visible
branch marks, arbitrary suppressed degree-two bends, and root insertions.
"""
import json,sys,zipfile,hashlib
from pathlib import Path
from itertools import permutations
from collections import Counter,defaultdict
E=[(i,(i+1)%6 if i<6 else 6+(i-5)%6) for i in range(12)]
TL={0,2,4};SL={6,7,9,10};LEAVES=TL|SL
def edgesig(a,b):return tuple(sorted((a,b)))
def path(es,a,b):
    todo=[(a,)];seen={a}
    for p in todo:
        if p[-1]==b:return p
        for e in es:
            if p[-1] in e:
                v=e[0]^e[1]^p[-1]
                if v not in seen:seen.add(v);todo.append(p+(v,))
    raise AssertionError("tree")
def contours(m,b):
    links=[];adj=defaultdict(list)
    for i,(e,f) in enumerate(m):
        for j in (0,1):
            u,v=E[e][j],E[f][j^((b>>i)&1)];k=len(links);links.append((u,v));adj[u].append((v,k));adj[v].append((u,k))
    seen=set();cs=[]
    for u in range(12):
        if u in seen:continue
        p=[];v=u;k=-1
        while True:
            assert v not in seen;seen.add(v);p.append(v)
            v,k=next(x for x in adj[v] if x[1]!=k)
            if v==u:break
        cs.append(p)
    return cs,links
def w_orders(c,links,tr,sr):
    C=set(c);s=C&SL;t=C&tr;r=C&sr
    if len(s)!=2 or s in ({6,7},{9,10}) or len(t)!=1+len(r) or len(C)!=len(s|t|r):return []
    a,z=sorted(s);result=[]
    for T in permutations(t):
        for S in permutations(r):
            o=(a,)+tuple(v for x in zip(T,S) for v in x)+(T[-1],z)
            pos={v:i for i,v in enumerate(o)}
            L=[tuple(sorted((pos[u],pos[v]))) for u,v in links if u in C]
            if any(i==j for i,j in L):continue
            if not all(sum(i<=k<j for i,j in L)==2 for k in range(len(o)-1)):continue
            if not all(sum(i<k<j for i,j in L)==1 for k in range(1,len(o)-1)):continue
            result.append(o)
    return result
def prufer(leaves,branch):
    # d(v)-1: each trivalent label occurs twice, leaves do not.
    for seq in set(permutations(tuple(v for v in branch for _ in range(2)))):
        d=Counter(seq);unused=set(leaves)|set(branch);es=[]
        for v in seq:
            u=min(w for w in unused if not d[w]);unused.remove(u);d[v]-=1;es.append(edgesig(u,v))
        es.append(tuple(sorted(unused)));yield tuple(sorted(es))
def tree_test(Y,branch,tr,sr):
    leaves=[v for v in Y if v in LEAVES];assert len(leaves)==5
    roots=sorted(set(Y)&(tr|sr))
    visible=set(branch)&set(range(12));assert visible<=set(Y)
    gaps=[];loc={}
    for a in leaves:
        p=[a];i=Y.index(a)
        while True:
            i=(i+1)%len(Y);p.append(Y[i])
            if Y[i] in LEAVES:break
        k=len(gaps);gaps.append(p)
        for v in p[1:-1]:loc[v]=k
    def target(v):return 0 if v<6 or v==14 else 1
    def omega(v):return 2 if v in TL else 3 if v in SL else 12 if v>=12 else 6
    ordered=positive=0
    def evaltree(es):
        nonlocal ordered,positive
        paths=[path(es,g[0],g[-1]) for g in gaps]
        if any([v for v in p if v in LEAVES or loc.get(v)==i]!=g for i,(p,g) in enumerate(zip(paths,gaps))):return
        ordered+=1
        # Exact signed tree-cut sum, not recursive forward angle propagation.
        deg=Counter(v for e in es for v in e)
        w={v:(1-2*target(v))*(6*d-omega(v)) for v,d in deg.items()}
        if sum(w.values())!=0:return
        for a,b in es:
            for u,v in ((a,b),(b,a)):
                visited={v};todo=[v]
                for x in todo:
                    for e in es:
                        if e==edgesig(u,v) or x not in e:continue
                        y=e[0]^e[1]^x
                        if y not in visited:visited.add(y);todo.append(y)
                alpha=6+(1-2*target(u))*sum(w[x] for x in visited)
                if not 0<alpha<12:return
        positive+=1
    def insert(es,i):
        if i==len(roots):evaltree(es);return
        v=roots[i];g=gaps[loc[v]];p=path(es,g[0],g[-1])
        for a,b in zip(p,p[1:]):
            e=edgesig(a,b);insert(tuple(sorted([x for x in es if x!=e]+[edgesig(a,v),edgesig(v,b)])),i+1)
    for es in prufer(leaves,branch):
        paths=[path(es,g[0],g[-1]) for g in gaps]
        usage=Counter(edgesig(a,b) for p in paths for a,b in zip(p,p[1:]))
        if any(usage[e]!=2 for e in es):continue
        if any(v not in paths[loc[v]] for v in visible):continue
        insert(es,0)
    return ordered,positive
def field(m,b):
    off=[0,0,8,8,16,16,0,6,6,12,18,18]
    rows=[]
    for i,(e,f) in enumerate(m):
        u,v=int(e>=6),int(f>=6);bit=b>>i&1;h=bit^1^u^v;s=1-2*h
        rows.append((-h,v-s*u,off[f]-s*off[e]+12*bit))
    rank=any(a*d-b*c for a,b,_ in rows for c,d,_ in rows)
    residue=any(all((a*x+b*y+c)%24==0 for a,b,c in rows) for x in (0,8,16) for y in range(24))
    return rank and not residue
def audit(replay,old):
    out=[]
    byname={r["tkind"]+r["kind"]:r for r in replay["results"]}
    for name,r in byname.items():
        if name=="D3C1":
            keys=[json.loads(x) for x in r["newKeys"]];assert len(keys)==48 and all(field(m,b) for m,b in keys)
            out.append({"profile":name,"fieldKeys":len(keys),"residueContradictions":48})
            continue
        want={(tuple(map(tuple,x["m"])),x["b"]) for x in old["rows"] if x["t"]+x["k"]==name}
        got={(tuple(map(tuple,x["m"])),x["b"]) for x in r["survivors"]};assert got==want
        tr={1,3,5}-({5} if name.startswith("E1") else set())
        sr={8,11}-({11} if name.endswith("B3") else set())
        branch=[5 if name.startswith("E1") else 14,12,11 if name.endswith("B3") else 13]
        stats=Counter()
        for m,b in got:
            cs,links=contours(m,b);Y=next(c for c in cs if 0 in c)
            assert TL<=set(Y) and len(set(Y)&LEAVES)==5
            assert len(cs)==2
            W=next(c for c in cs if c!=Y);orders=w_orders(W,links,tr,sr);assert len(orders)==1
            n,p=tree_test(Y,branch,tr,sr);assert not p,(name,m,b,p)
            stats["keys"]+=1;stats["W_orders"]+=len(orders);stats["ordered"]+=n;stats["positive"]+=p
        out.append({"profile":name,**stats,"exactArchivedKeys":True})
    return {"scope":"Independent C2 field terminal and five-leaf tree cut-angle checks; historical upstream replay separate", "results":out}
if __name__=="__main__":
    replay=json.loads(Path(sys.argv[1]).read_text())
    raw=Path(sys.argv[2]).read_bytes();assert hashlib.md5(raw).hexdigest()=="dfb4dad57bbad7f1853acb43873437ab"
    with zipfile.ZipFile(sys.argv[2]) as z:old=json.loads(z.read("sources/results/coordinator_c2_upstream_replay_20261204_1149.json"))
    print(json.dumps(audit(replay,old),indent=2))
