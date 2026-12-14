from search_r02_feas import regular, pool, im, pre, reg
from shapely.geometry import Polygon
from shapely.ops import unary_union, polygonize
from shapely import make_valid, set_precision
from collections import Counter
import numpy as np

def run(m,n,ids,limit=24):
    v,w=regular(m),regular(n);S,T=Polygon(v),Polygon(w);P=pool(v,w);gs=[P[i] for i in ids]
    def fix(p):return reg(set_precision(make_valid(p),1e-9))
    def union(ps):return fix(unary_union(ps))
    def dif(a,b):return fix(a.difference(b))
    def its(a,b):return fix(a.intersection(b))
    def image(p,i):M,t,_=gs[i];return fix(im(p,M,t))
    def inverse(p,i):M,t,_=gs[i];return fix(pre(p,M,t))
    S,T=fix(S),fix(T);D=[its(S,inverse(T,i)) for i in range(4)]
    def propagate(D):
        for _ in range(40):
            I=[image(d,i) for i,d in enumerate(D)]
            if dif(S,union(D)).area>1e-6 or dif(T,union(I)).area>1e-6:return 'leak',D
            F=[]
            for i in range(4):F.append(union([dif(D[i],union([D[j] for j in range(4) if j!=i])),inverse(dif(I[i],union([I[j] for j in range(4) if j!=i])),i)]))
            FI=[image(f,i) for i,f in enumerate(F)]
            if any(its(F[i],F[j]).area>1e-6 or its(FI[i],FI[j]).area>1e-6 for i in range(4) for j in range(i)):return 'collision',D
            new=[dif(D[i],union([F[j] for j in range(4) if j!=i]+[inverse(FI[j],i) for j in range(4) if j!=i])) for i in range(4)]
            if min(d.area for d in new)<1e-7:return 'empty',new
            delta=sum(d.area for d in D)-sum(d.area for d in new);D=new
            if delta<1e-7:break
        I=[image(d,i) for i,d in enumerate(D)]
        if dif(S,union(D)).area>1e-6 or dif(T,union(I)).area>1e-6:return 'leak',D
        if all(its(D[i],D[j]).area<1e-6 and its(I[i],I[j]).area<1e-6 for i in range(4) for j in range(i)):
            return ('numerical-witness' if all(d.geom_type=='Polygon' and not d.interiors for d in D) else 'bad-topology'),D
        return 'ambiguous',D
    todo=[D];hist=Counter();visited=0
    while todo and visited<limit:
        D=todo.pop();visited+=1
        try:
            st,D=propagate(D);hist[st]+=1
            if st=='numerical-witness':print('WITNESS',[(M.tolist(),t.tolist(),sg) for M,t,sg in gs],[list(d.exterior.coords) for d in D]);break
            if st!='ambiguous':continue
            # whole-cell branching, deliberately not exhaustive for arbitrary Jordan or polygon cuts
            cells=list(polygonize(unary_union([d.boundary for d in D])))
            ambiguous=[]
            for cell in cells:
                if cell.area<1e-6:continue
                pt=cell.representative_point();owners=[i for i,d in enumerate(D) if d.covers(pt)]
                if len(owners)>1:ambiguous.append((cell,owners))
            if not ambiguous:hist['no-cell']+=1;continue
            cell,owners=max(ambiguous,key=lambda z:z[0].area)
            for i in owners:todo.append([d if j==i else dif(d,cell) for j,d in enumerate(D)])
        except Exception:hist['geometry-error']+=1
    print('BRANCH',m,n,ids,'visited',visited,'pending',len(todo),'hist',dict(hist),flush=True)
if __name__=='__main__':run(4,8,[60,3939,6633,9384])
