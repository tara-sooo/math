#!/usr/bin/env python3
"""Check all archived D2xA5 terminal keys, without running upstream code.

This does NOT regenerate the 868-key set from the 4,941 partial groups.
"""
import itertools, collections, json, sys, urllib.request, zipfile, io, hashlib
from pathlib import Path
from audit_c3 import URL, MD5
ENTRY="sources/results/support_general_a5_coverage_original467_forward_index_20261204_0920.json"
def det(a):
    if len(a)==1:return a[0][0]
    return sum((-1)**i*x*det([row[:i]+row[i+1:] for row in a[1:]]) for i,x in enumerate(a[0]) if x)
def audit(raw):
    assert hashlib.md5(raw).hexdigest()==MD5
    with zipfile.ZipFile(io.BytesIO(raw)) as z:j=json.loads(z.read(ENTRY))
    # Report 28 appendix E.3 / original terminal chart.
    E=[(i,(i+1)%6 if i<6 else 6+(i-5)%6) for i in range(12)]+[(13,12),(12,14),(13,14),(16,15),(15,17),(16,17)]
    base=[0,0,8,8,16,16,0,0,6,12,12,18,0,0,0,0,0,0]
    T=lambda e:e<6 or 12<=e<15
    group=lambda e:0 if e<6 else 1 if e<12 else 2 if e<15 else 3
    leaves={0,2,4,6,8,9,11}
    counts=collections.Counter(); hist=collections.Counter();denhist=collections.Counter();seen=set()
    for r in j["rows"]:
        kind=r["kind"];m=r["key"];key=tuple(sorted((min(e,f),max(e,f),b) for e,f,b in m))
        assert key not in seen and sorted(x for e,f,b in m for x in (e,f))==list(range(18))
        seen.add(key)
        assert all(b in (0,1) for e,f,b in m)
        counts[kind]+=1
        if kind=="forest":
            par=list(range(18))
            def find(v):
                while par[v]!=v:v=par[v]
                return v
            for e,f,b in m:
                for h in (0,1):par[find(E[e][h])]=find(E[f][h^b])
            cs=collections.defaultdict(set)
            for v in range(18):cs[find(v)].add(v)
            ls=[s&leaves for s in cs.values()]
            assert len(cs)==3 and sorted(map(len,ls))==[2,2,3] and {0,2,4} in ls
            hist["2+2+3"]+=1
        elif kind=="ground":
            mate={e:f for e,f,b in m}|{f:e for e,f,b in m}
            assert mate[14]<12 and mate[17]<12
            rows=[]
            for e,f,b in m:
                if max(e,f)>=12:continue
                u,v=int(e>=6),int(f>=6);h=b^1^u^v;s=1-2*h
                rows.append((-h,v-s*u,base[f]-s*base[e]+12*b))
            dets=[abs(a*e-b*d) for (a,b,c),(d,e,f) in itertools.combinations(rows,2) if a*e-b*d]
            assert dets
            den=min(dets);denhist[den]+=1
            # A nonzero minor bounds all possible rational constant residues:
            # x,y lie in (1/den) Z modulo 24.
            assert not any(all((a*x+b*y+c*den)%(24*den)==0 for a,b,c in rows)
                           for x in range(24*den) for y in range(24*den))
        elif kind=="cyclic":
            assert any((min(e,f),max(e,f),b) in [(0,1,1),(2,3,1),(4,5,1)] for e,f,b in m)
            A=[]
            for e,f,b in m:
                h=int(T(e)==T(f))^b^int(e in (14,17))^int(f in (14,17));s=1-2*h
                v=[0]*4;v[group(f)]+=1;v[group(e)]-=s;A.append(v)
            assert any(det(list(sub)) for sub in itertools.combinations(A,4))
        else:raise AssertionError(kind)
    assert counts=={"ground":401,"forest":446,"cyclic":21}
    return dict(scope="archived A5 terminal predicates only, not independent upstream orbit generation or physical entrance",
                archive_md5=MD5,unique_keys=len(seen),counts=dict(counts),forest_leaf_splits=dict(hist),ground_min_abs_minor=dict(denhist))
def main():
    raw=Path(sys.argv[1]).read_bytes() if len(sys.argv)>1 else urllib.request.urlopen(URL,timeout=30).read()
    print(json.dumps(audit(raw),ensure_ascii=False,indent=2))
if __name__=="__main__":
    main()
