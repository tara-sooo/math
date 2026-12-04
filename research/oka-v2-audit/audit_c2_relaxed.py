#!/usr/bin/env python3
"""C2 lens relaxed necessary candidate enumeration (D1xA4, D3xA6).
Independent rational RREF, 24 flags, ordered W and resource partitions.
Uses shared independent C3 pairing/metric helpers; compares exact archive sets.
"""
import hashlib, io, json, sys, urllib.request, zipfile
from collections import Counter
from itertools import permutations, product
from pathlib import Path
from functools import lru_cache
from audit_c3 import pairings, metric, contours, URL, MD5
ENTRY="sources/research/coordinator_c2_b52_transfer_crosswalk_20261202_0423.json"
SIDE=(0,0,1,1,2,2,3,4,4,5,6,6)
DIR=(0,0,8,8,16,16,0,6,6,12,18,18)
E=[(i,(i+1)%6 if i<6 else 6+(i-5)%6) for i in range(12)]
TL={0,2,4};SL={6,7,9,10};TR={1,3,5};SR={8,11}
def field(m,b):
    rows=[];mixed=[];square_dirs=set();same_reflect=False
    for i,(e,f) in enumerate(m):
        u,v=int(e>=6),int(f>=6);bit=(b>>i)&1
        h=bit^1^u^v;s=1-2*h
        rows.append((-h,v-s*u,DIR[f]-s*DIR[e]+12*bit))
        if u!=v:mixed.append(bit);square_dirs.add(DIR[f]%12)
        else:same_reflect|=bool(h)
    if len(square_dirs)==2 and (same_reflect or len(set(mixed))>1):return False
    rank=any(a*e-b*d for a,b,c in rows for d,e,f in rows)
    return not rank or any(all((a*x+b*y+c)%24==0 for a,b,c in rows) for x in (0,8,16) for y in range(24))

def w_orders(c,links):
    c=set(c);s=sorted(c&SL);tr=sorted(c&TR);sr=sorted(c&SR)
    if len(s)!=2 or set(s) in ({6,7},{9,10}) or len(tr)!=len(sr)+1 or len(c)!=2+len(tr)+len(sr):return []
    out=[]
    for t in permutations(tr):
        for q in permutations(sr):
            order=[s[0]]
            for i,u in enumerate(t):
                order.append(u)
                if i<len(q):order.append(q[i])
            order.append(s[1]);pos={v:i for i,v in enumerate(order)}
            ls=[tuple(sorted((pos[u],pos[v]))) for u,v in links if u in c]
            if any(a==b for a,b in ls):continue
            if all(sum(a<=i<b for a,b in ls)==2 for i in range(len(order)-1)) and all(sum(a<i<b for a,b in ls)==1 for i in range(1,len(order)-1)):
                out.append(order)
    return out
def budget(circles,good):
    # Treat hidden trivalent sites as separate atoms, just as in C3.
    # A port-free component can contain hidden triples only with zero signed
    # deficiency. No condition is put on invisible degree-two cycles.
    atoms=[]
    for c,g in zip(circles,good):
        s=set(c);t=len(s&TL);q=len(s&SL)
        atoms.append((4*t-3*q+6*(len(s&TR)-len(s&SR)),t+q,0,t,q,1,bool(g)))
    atoms.extend(((6,0,1,0,0,0,False),(-6,0,1,0,0,0,False),(-6,0,1,0,0,0,False)))
    @lru_cache(None)
    def rec(rem,w):
        if not rem:return w==1
        x,*rest=rem
        for mask in range(1<<len(rest)):
            block=[x]+[i for j,i in enumerate(rest) if mask>>j&1]
            d,l,b,t,q,n=[sum(atoms[i][j] for i in block) for j in range(6)]
            if d or t not in (0,3) or q%2 or 2+b-l<0 or (2+b-l)%2 or 2*(n-1)>2+b-l:continue
            is_w=l==2 and q==2 and b==0
            if is_w and (n!=1 or not any(atoms[i][6] for i in block) or w):continue
            if rec(tuple(i for j,i in enumerate(rest) if not(mask>>j&1)),w+int(is_w)):return True
        return False
    return rec(tuple(range(len(atoms))),0)
def audit(raw):
    assert hashlib.md5(raw).hexdigest()==MD5
    with zipfile.ZipFile(io.BytesIO(raw)) as z:archive=json.loads(z.read(ENTRY))["keys"]
    found=set();tally=Counter()
    for m in pairings(tuple(range(12))):
        tally["match"]+=1
        if metric(SIDE,m)==0:continue
        tally["consistent"]+=1
        for b in range(64):
            tally["signed"]+=1
            if not field(m,b):continue
            tally["fieldRetained"]+=1
            cs=contours(m,b)
            links=[(E[e][j],E[f][j^((b>>i)&1)]) for i,(e,f) in enumerate(m) for j in (0,1)]
            good=[w_orders(c,links) for c in cs]
            if not any(good):continue
            tally["orderedW"]+=1
            if not budget(cs,good):continue
            tally["budget"]+=1
            found.add(json.dumps([m,b],separators=(",",":")))
    out={}
    for t,s in (("D1","A4"),("D3","A6")):
        rows=[r for r in archive if r["t"]==t and r["k"]==s]
        keys={json.dumps([r["m"],r["b"]],separators=(",",":")) for r in rows}
        assert len(keys)==len(rows)==len(found) and keys==found,(t,s,len(found))
        out[t+"x"+s]={"keys":len(keys),"covered":sum(bool(r["covered"]) for r in rows)}
    return {"scope":"relaxed finite C2 lens entrance; geometry, W necessity, field lemma and physical transfer required",
            "archive_md5":MD5,"tally":dict(tally),"exact_key_sets":out,"keys":sorted(found)}
if __name__=="__main__":
    raw=Path(sys.argv[1]).read_bytes() if len(sys.argv)>1 else urllib.request.urlopen(URL,timeout=45).read()
    print(json.dumps(audit(raw),indent=2))
