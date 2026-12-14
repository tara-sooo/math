import math, numpy as np
from itertools import product
from scipy.optimize import milp, Bounds, LinearConstraint
from scipy.sparse import csr_matrix
from shapely.geometry import Polygon
from shapely.ops import unary_union
from shapely.affinity import affine_transform

def regular(n):
    R=(2/(n*math.sin(2*math.pi/n)))**.5
    a=2*np.pi*np.arange(n)/n
    return R*np.stack((np.cos(a),np.sin(a)),1)
def anchors(v):
    return np.concatenate((np.zeros((1,2)),v,(v+np.roll(v,-1,axis=0))/2,v/2))
def samples(v):
    b=np.concatenate([v*(1-t)+np.roll(v,-1,axis=0)*t for t in [0,.25,.5,.75]])
    return np.concatenate([b,b/2,np.zeros((1,2))])
def inside(x,v):
    e=np.roll(v,-1,axis=0)-v; z=x[...,None,:]-v
    return np.all(e[:,0]*z[...,1]-e[:,1]*z[...,0]>=-1e-9,axis=-1)
def pool(v,w):
    L=math.lcm(len(v),len(w)); out={}; a,b=anchors(v),anchors(w)
    e=v[1]-v[0]; f=w[1]-w[0]
    av=np.arctan2(e[1],e[0]); aw=np.arctan2(f[1],f[0])
    for sg in (1,-1):
        for j in range(2*L):
            th=aw-sg*av+j*np.pi/L; c,s=np.cos(th),np.sin(th)
            M=np.array([[c,-sg*s],[s,sg*c]])
            for x,y in product(a,b):
                t=y-M@x; key=tuple(np.round(np.r_[M.ravel(),t],11))
                out[key]=(M,t,sg)
    return list(out.values())
def im(p,M,t): return affine_transform(p,[*M.ravel(),*t])
def pre(p,M,t): return im(p,M.T,-M.T@t)
def reg(p):
    if p.is_empty:return Polygon()
    if p.geom_type in ('Polygon','MultiPolygon'):return p
    return unary_union([q for q in getattr(p,'geoms',[]) if q.geom_type in ('Polygon','MultiPolygon')])
def force(S,T,gs):
    D=[reg(S.intersection(pre(T,M,t))) for M,t,_ in gs]
    for _ in range(16):
        I=[im(d,M,t) for d,(M,t,_) in zip(D,gs)]
        if S.difference(unary_union(D)).area>1e-7 or T.difference(unary_union(I)).area>1e-7:return 'leak',D
        F=[]
        for i,(M,t,_) in enumerate(gs):
            a=D[i].difference(unary_union([D[j] for j in range(4) if j!=i]))
            b=I[i].difference(unary_union([I[j] for j in range(4) if j!=i]))
            F.append(reg(a.union(pre(b,M,t))))
        FI=[im(f,M,t) for f,(M,t,_) in zip(F,gs)]
        if any(F[i].intersection(F[j]).area>1e-7 or FI[i].intersection(FI[j]).area>1e-7 for i in range(4) for j in range(i)):return 'collision',D
        new=[]
        for i,(M,t,_) in enumerate(gs):
            block=unary_union([F[j] for j in range(4) if j!=i]+[pre(FI[j],M,t) for j in range(4) if j!=i])
            new.append(reg(D[i].difference(block)))
        if any(d.area<1e-8 for d in new):return 'empty',new
        delta=sum(d.area for d in D)-sum(d.area for d in new);D=new
        if delta<1e-9:break
    I=[im(d,M,t) for d,(M,t,_) in zip(D,gs)]
    if any(D[i].intersection(D[j]).area>1e-7 or I[i].intersection(I[j]).area>1e-7 for i in range(4) for j in range(i)):return 'ambiguous',D
    if all(d.geom_type=='Polygon' and not d.interiors and d.is_valid for d in D) and S.symmetric_difference(unary_union(D)).area<1e-7 and T.symmetric_difference(unary_union(I)).area<1e-7:return 'numerical-witness',D
    return 'bad-topology',D

def run(m,n,iters,tlim):
    v,w=regular(m),regular(n); S,T=Polygon(v),Polygon(w); xs,ys=samples(v),samples(w)
    raw=pool(v,w); gs=[]; C=[]; objs=[]
    for M,t,sg in raw:
        a=inside(xs@M.T+t,w); b=inside((ys-t)@M,v)
        if not a.any() or not b.any():continue
        gs.append((M,t,sg)); C.append(np.r_[a,b]); objs.append(a.sum()/len(xs)+b.sum()/len(ys))
    C=np.array(C,dtype=float).T; N=len(gs); obj=np.zeros(N)
    rows=[np.ones(N),np.array([g[2]>0 for g in gs],float),*C]
    lo=[4,1,*([1]*len(C))]; hi=[4,3,*([np.inf]*len(C))]
    print('PAIR',m,n,'raw',len(raw),'pool',N,'sample_rows',len(C),flush=True)
    counts={}
    for k in range(iters):
        res=milp(obj,integrality=np.ones(N),bounds=Bounds(0,1),constraints=LinearConstraint(csr_matrix(np.array(rows)),lo,hi),options={'time_limit':tlim,'mip_rel_gap':0.02})
        if res.x is None:print(' no tuple, status',res.status,flush=True);break
        ids=np.where(res.x>.5)[0]
        if len(ids)!=4 or np.min(C[:,ids].sum(axis=1))<1:print(' no feasible integer incumbent',flush=True);break
        gg=[gs[i] for i in ids];ds=[S.intersection(pre(T,M,t)) for M,t,_ in gg]; ii=[im(d,M,t) for d,(M,t,_) in zip(ds,gg)]
        s_gap=S.difference(unary_union(ds)); t_gap=T.difference(unary_union(ii));leak=max(s_gap.area,t_gap.area)
        if leak>1e-8:
            state='initial-leak'
            for p,isS in [(s_gap,True),(t_gap,False)]:
                if p.area>1e-8:
                    for q in (list(p.geoms) if p.geom_type=='MultiPolygon' else [p]):
                        if q.area<1e-8:continue
                        pt=np.array(q.representative_point().coords[0]);mask=np.array([inside(M@pt+t,w) if isS else inside(M.T@(pt-t),v) for M,t,_ in gs],float)
                        rows.append(mask);lo.append(1);hi.append(np.inf)
        else:
            try:state,polys=force(S,T,gg)
            except Exception as e:state='geometry-error'
            if state=='numerical-witness': print('WITNESS',[(M.tolist(),t.tolist(),sg) for M,t,sg in gg],[list(p.exterior.coords) for p in polys],flush=True)
        counts[state]=counts.get(state,0)+1;mask=np.zeros(N);mask[ids]=1;rows.append(mask);lo.append(-np.inf);hi.append(3)
        print(' ',k,ids.tolist(),state,'leak',round(leak,9),'status',res.status,flush=True)
    print(' SUMMARY',m,n,counts,flush=True)
if __name__=='__main__':
    import argparse
    ap=argparse.ArgumentParser();ap.add_argument('--iters',type=int,default=4);ap.add_argument('--time',type=float,default=1);a=ap.parse_args()
    for m,n in [(3,5),(3,6),(4,5),(4,6),(4,8)]:run(m,n,a.iters,a.time)
