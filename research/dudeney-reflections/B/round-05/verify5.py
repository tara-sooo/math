"""Use B4's exact ray arithmetic, excluding all possible virtual rays."""
from pathlib import Path
from collections import Counter,defaultdict
from itertools import combinations,product
from functools import lru_cache
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent.parent/'round-04'))
# local working directory fallback; committed repo uses sibling round-04.
if not (Path(sys.path[0])/'verify.py').exists():sys.path[0]=str(Path(__file__).resolve().parent.parent/'b4')
import verify as b4
from layouts5 import effective,key,encode
b4.sign=lru_cache(None)(b4.sign)

def origins():
    groups={}
    for name,e,r in effective():
        k=key(e);g=groups.setdefault(k,[])
        for rot in (0,2,4,6):
            if tuple(sorted(((p+rot)%8,d) for p,d in e))==k:
                phys=tuple(d for p,d in sorted(((p+rot)%8,d) for p,d in r))
                g.append((name,phys))
    return groups

def rowcut(vs,z):
    P,Q,b,neg=map(int,z[:4]);p=list(map(int,z[4:]));assert len(p)==12
    assert all(0<=p[i]<12 and p[p[i]]==i and p[i]!=i for i in range(12))
    y=[((P>>i)&1)-((Q>>i)&1) for i in range(7)];assert not P&Q
    coeff=[y[vs[i][3]]+y[vs[j][3]] for i,j in enumerate(p) if i<j]
    assert max(coeff)<=0 and neg==any(c<0 for c in coeff)
    assert b==8*sum(y[:3])+5*sum(y[3:])
    s=b4.sign(2*sum(y[:3])+b4.A*sum(y[3:]))
    assert s>0 or (s==0 and neg)

def masks(e,phys):
    choices=[list(combinations(range(d-1),d-p)) for (_,d),p in zip(e,phys)]
    for z in product(*choices):yield frozenset((i+6,k) for i,ks in enumerate(z) for k in ks)

def filter_data(data,phys,fake):
    ineq,tips,pos,vs=data
    ineq=[(name,x) for name,x in ineq if not any(name.startswith(f'v{j}ray{i}half') for j,i in fake)]
    tips=[z for z in tips if z[:2] not in fake]
    vs=vs[:6]+[(p,d,a,row) for (p,_,a,row),d in zip(vs[6:],phys)]
    return ineq,tips,pos,vs

def main():
    groups=origins(); stats=defaultdict(Counter);allstats=Counter()
    for i,(e,os) in enumerate(groups.items()):
        ct=Counter();vs=sum(encode(e),[]); seen=set()
        for line in Path(f'core{i}.log').read_text().splitlines():
            z=line.split()
            if z[0]=='rowcut':rowcut(vs,z[1:]);ct['cuts']+=1
            if z[0]=='summary':assert int(z[7])==ct['records']==len(seen)
            if z[0]!='record':continue
            mask=int(z[2]);slots=list(map(int,z[4:14]));p=list(map(int,z[15:]));seen.add((mask,tuple(slots)));ct['records']+=1
            data=b4.constraints(e,slots,mask,p)
            for phys in sorted(set(p for _,p in os)):
                names=sorted(set(n.rsplit('_',1)[0] for n,q in os if q==phys))
                for fake in masks(e,phys):
                    fd=filter_data(data,phys,fake)
                    free=set().union(*(x.free_symbols for _,x in fd[0]))-{b4.A}
                    result=b4.reject(fd) if len(free)<=1 else None
                    outcome='reject' if result is not None else 'survive'
                    ct[outcome]+=1
                    for n in names:stats[n][outcome]+=1
                    print(outcome,i,mask,'slots',*slots,'partners',*p,'phys',*phys,'fake',sorted(fake),'names',names,'certificate',result)
        print('summary_geometry',i,dict(ct),flush=True);allstats.update(ct)
    print('physical',dict(stats));print('TOTAL',dict(allstats))
if __name__=='__main__':main()
