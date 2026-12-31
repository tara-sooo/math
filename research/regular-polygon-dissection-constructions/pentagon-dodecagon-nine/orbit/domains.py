"""Interior connected components of the admissible domain of a single motion."""
from pack import *
from collections import defaultdict

def apply_to(t,x):
    o,r,sg=t
    return add(o,add(times(x[0],r),times(sg*x[1],(-r[1],r[0]))))

@lru_cache(10000)
def common(x,y,t):
    b=tuple(apply_to(t,z) for z in x)
    return clip(ccw(b),y)

@lru_cache(1000)
def domain(aa,bb,mask,t):
    g=[j for j in range(10) if mask>>j&1]
    polys=[]
    pairs=[]
    for j,h in product(g,repeat=2):
        z=common(aa[j],bb[h],t)
        if z:
            polys.append(z)
            pairs.append(10*j+h)
    vs,fs=arrangement(polys)
    c=list(range(len(fs)))
    for j,h in combinations(range(len(fs)),2):
        if set(edges(fs[j]))&{(y,x) for x,y in edges(fs[h])}:
            c=[c[h] if x==c[j] else x for x in c]
    return [[p for p,label in zip(pairs,c) if label==k] for k in sorted(set(c))]

def generate_domains(filename):
    cases=defaultdict(list)
    for line in open(filename):
        tag,mask,omit,perm=line.split()
        cases[tag].append((int(mask),int(omit),perm))
    for tag,aa,bb,mm in instances():
        for mask,omit,perm in cases.pop(tag,[]):
            print(tag,mask,omit,perm)
            for i in range(10):
                if i==omit or not mask>>i&1:continue
                groups=domain(tuple(aa),tuple(bb),mask,mm[i][int(perm[i])])
                print(len(groups))
                for x in groups:print(len(x),*x)
            sys.stdout.flush()
    assert not cases

if __name__=='__main__':generate_domains(sys.argv[1])

