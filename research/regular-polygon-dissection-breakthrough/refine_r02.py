import numpy as np, math, json
from itertools import product
from scipy.optimize import minimize
from shapely.geometry import Polygon
from shapely.ops import unary_union
from search_r02_feas import regular,anchors,samples,inside,pool,im,pre,force,reg

def score(S,T,gs):
    D=[reg(S.intersection(pre(T,M,t))) for M,t,_ in gs]
    I=[im(d,M,t) for d,(M,t,_) in zip(D,gs)]
    leak=S.difference(unary_union(D)).area+T.difference(unary_union(I)).area
    F=[]
    for i,(M,t,_) in enumerate(gs):
        a=D[i].difference(unary_union([D[j] for j in range(4) if j!=i]))
        b=I[i].difference(unary_union([I[j] for j in range(4) if j!=i]))
        F.append(reg(a.union(pre(b,M,t))))
    FI=[im(f,M,t) for f,(M,t,_) in zip(F,gs)]
    collision=sum(F[i].intersection(F[j]).area+FI[i].intersection(FI[j]).area for i in range(4) for j in range(i))
    return leak+collision,leak,collision

def unpack(x,signs):
    gs=[]
    for (th,tx,ty),sg in zip(x.reshape(4,3),signs):
        c,s=np.cos(th),np.sin(th)
        gs.append((np.array([[c,-sg*s],[s,sg*c]]),np.array([tx,ty]),sg))
    return gs

def run(m,n,starts=300,refine_count=2,maxfev=800):
    rng=np.random.default_rng(1028+m*100+n)
    v,w=regular(m),regular(n); S,T=Polygon(v),Polygon(w); xs,ys=samples(v),samples(w)
    gs=pool(v,w); C=np.array([np.r_[inside(xs@M.T+t,w),inside((ys-t)@M,v)] for M,t,_ in gs],dtype=np.float32)
    det=np.array([g[2] for g in gs]); best=[]; seen=set(); hist={}; total=0
    for k in range(starts):
        uncovered=np.ones(C.shape[1],dtype=np.float32);ids=[]
        for j in range(4):
            # randomized weighted gain, with positive and negative orientations in first two choices
            mask=det==(1 if j==0 else -1) if j<2 else np.ones(len(gs),dtype=bool)
            weight=uncovered*rng.uniform(.7,1.3,len(uncovered))
            gain=C@weight;gain[~mask]=-1;gain[ids]=-1
            # randomly pick within top 40, favor high gain
            inds=np.argpartition(gain,-40)[-40:];i=int(rng.choice(inds));ids.append(i)
            uncovered*=1-C[i]
        if uncovered.any():continue
        key=tuple(sorted(ids))
        if key in seen:continue
        seen.add(key);gg=[gs[i] for i in ids]; total+=1
        try: z,l,c=score(S,T,gg)
        except Exception:
            hist['score-error']=hist.get('score-error',0)+1;continue
        best.append((z,key,l,c))
        if l<1e-8:
            try: st,_=force(S,T,gg)
            except Exception:st='geometry-error'
        else:st='initial-leak'
        hist[st]=hist.get(st,0)+1
        if st in ('ambiguous','numerical-witness'): print('OPEN',m,n,key,st,flush=True)
    best.sort()
    print('GREEDY',m,n,len(gs),'tested',total,'hist',hist,'best',best[:3],flush=True)
    results=[]
    for z,key,l,c in best[:refine_count]:
        gg=[gs[i] for i in key];sg=[g[2] for g in gg]
        x0=np.array([[math.atan2(M[1,0],M[0,0]),*t] for M,t,_ in gg]).ravel()
        def obj(x):
            try:return score(S,T,unpack(x,sg))[0]
            except Exception:return 1000.
        opt=minimize(obj,x0,method='Powell',options={'maxfev':maxfev,'xtol':1e-6,'ftol':1e-9})
        gg2=unpack(opt.x,sg); val=score(S,T,gg2)
        try:st,pieces=force(S,T,gg2)
        except Exception:st='geometry-error';pieces=[]
        out=dict(ids=key,det=sg,initial=[z,l,c],final=val,evals=opt.nfev,state=st,params=opt.x.tolist())
        if st=='numerical-witness':out['pieces']=[list(d.exterior.coords) for d in pieces]
        results.append(out); print('REFINE',m,n,json.dumps(out),flush=True)
    return {'pair':[m,n],'pool':len(gs),'tested':total,'hist':hist,'refine':results}
if __name__=='__main__':
    import argparse
    ap=argparse.ArgumentParser();ap.add_argument('--pairs',default='3,5;3,6;4,5;4,6;4,8');ap.add_argument('--starts',type=int,default=300);ap.add_argument('--refines',type=int,default=2);ap.add_argument('--maxfev',type=int,default=800);a=ap.parse_args()
    out=[run(*map(int,p.split(',')),a.starts,a.refines,a.maxfev) for p in a.pairs.split(';')]
    print('RESULT',json.dumps(out))
