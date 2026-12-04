#!/usr/bin/env python3
"""Independent phase test for all 686 B2/A5 phase keys and eight chart gauges.
For each connected signed graph, rule out balanced components (rank deficiency)
and solve the constant-only congruences on the half-integer residue grid.
No author witness tree or code used.
"""
import hashlib, io, json, sys, urllib.request, urllib.parse, zipfile
from pathlib import Path
from collections import Counter
URL="https://zenodo.org/records/24826794/files/"+urllib.parse.quote("第28報（第2版）：再計算用付属資料.zip")+"?download=1"
MD5="dfb4dad57bbad7f1853acb43873437ab"
def parse(k,sep):
    b,rest=k.split(sep,1)
    return [tuple(map(int,p.split(",")))+((int(b)>>i)&1,) for i,p in enumerate(rest.split())]
def cls(e):return e//6 if e<12 else 2+(e>=15)
def target(e):return int(6<=e<12 or e>=15)
def equations(m,p,t,z):
    offsets=[0,0,8,8,16,16,0,0,6,12,12,18]+[0]*6
    def eps(e):
        return (p*target(e)) ^ ((t if e<15 else z)^int(e in (14,17)) if e>=12 else 0)
    for e,f,b in m:
        h=b^eps(e)^eps(f)^int(target(e)==target(f))
        s=1-2*h
        ce=offsets[e]*(1-2*p*target(e))
        cf=offsets[f]*(1-2*p*target(f))
        yield cls(e),cls(f),s,cf-s*ce-12*b
def analyze(m,p,t,z):
    adj=[[] for _ in range(4)]
    for u,v,s,c in equations(m,p,t,z):
        adj[u].append((v,s,-2*c))
        adj[v].append((u,s,2*s*c))
    remaining=set(range(4));components=[]
    while remaining:
        root=min(remaining)
        signs={root:1};queue=[root];unbalanced=False
        for u in queue:
            for v,s,c in adj[u]:
                if v not in signs:
                    signs[v]=s*signs[u];queue.append(v)
                elif signs[v]!=s*signs[u]:unbalanced=True
        assert unbalanced,("balanced component",m,p,t,z,root)
        remaining.difference_update(signs)
        # With irrational theta, each unbalanced connected component forces
        # 2*z_root = integer + rational*theta (mod 24). All constant terms
        # can be represented on the grid of half-integers mod 24.
        # Double all variables, enumerate 48 root residues; deterministic
        # constraint propagation, not a symbolic cycle-elimination witness.
        count=0
        for seed in range(48):
            values={root:seed};todo=[root];ok=True
            for u in todo:
                for v,s,c in adj[u]:
                    w=(s*values[u]+c)%48
                    if v not in values:values[v]=w;todo.append(v)
                    elif values[v]!=w:ok=False;break
                if not ok:break
            if ok:count+=1
        components.append(count)
    assert 0 in components,("constant residue exists",m,p,t,z)
    return len(components)
def audit(raw):
    assert hashlib.md5(raw).hexdigest()==MD5
    with zipfile.ZipFile(io.BytesIO(raw)) as z:
        load=lambda n:json.loads(z.read("sources/results/"+n+".json"))
        b0=load("team_A_d2b2_mode0_forest_first_20261204_0912")["records"]
        b1=load("coordinator_b2_mode1_phase_graph_join_20261204_1008")["witness"]
        a5=load("support_general_a5_coverage_original467_forward_index_20261204_0920")["rows"]
    data={"B2.mode0":[parse(r["key"],":") for r in b0 if r["terminal"]!="forest"],
          "B2.mode1":[parse(r["id"]," ") for r in b1 if r["term"]!="forest"],
          "A5":[r["key"] for r in a5 if r["kind"]!="forest"]}
    totals={}
    for name,ms in data.items():
        keys=set();hist=Counter()
        for m in ms:
            assert sorted(e for u,v,b in m for e in (u,v))==list(range(18))
            k=tuple(sorted((min(u,v),max(u,v),b) for u,v,b in m));assert k not in keys;keys.add(k)
            for p in range(2):
                for t in range(2):
                    for z in range(2):hist[analyze(m,p,t,z)]+=1
        totals[name]={"keys":len(keys),"charts":sum(hist.values()),"components_histogram":dict(hist)}
    assert [t["keys"] for t in totals.values()]==[120,144,422]
    return {"scope":"phase branch: independent signed graph rank and no constant-only congruence in every gauge; actual path supply required",
            "archive_md5":MD5,"keys":686,"charts":5488,"results":totals}
if __name__=="__main__":
    raw=Path(sys.argv[1]).read_bytes() if len(sys.argv)>1 else urllib.request.urlopen(URL,timeout=45).read()
    print(json.dumps(audit(raw),indent=2))
