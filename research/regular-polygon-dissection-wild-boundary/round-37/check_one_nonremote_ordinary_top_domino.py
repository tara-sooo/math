"""Round 37, exact one-ordinary-tangent top-domino separation.
Run: python check_one_nonremote_ordinary_top_domino.py [--far] [--jobs=N] [--mode=Zwv|Zev|Wwv|Wwb|Wbv|Wbb].
Each chart covers one free half-angle quadrant and an exact enclosure of its tangent partner.
Positive integer dual/Bernstein tests alone certify branches; open boxes fail.
"""
import sys, warnings, os
from itertools import product
from math import comb, lcm, isqrt
os.environ['OPENBLAS_NUM_THREADS']='1';os.environ['OMP_NUM_THREADS']='1';os.environ['MKL_NUM_THREADS']='1'
import numpy as np
from scipy.optimize import linprog, OptimizeWarning
warnings.filterwarnings('ignore',category=OptimizeWarning)
F=1<<18; H=1<<21; N=13; ms=(2,2,1)
def root4(x):
    return isqrt(isqrt(x))
HF=root4(3*F**4); RF=root4(F**4//3); SF=isqrt(3*F*F)
def elt(i=None,x=0):
    w=np.zeros(N+1,dtype=object); w[-1]=x
    if i is not None:w[i]=F
    return w
zz=elt();oo=elt(x=F)
def vt(x,y):return np.stack([x,y])[:,None,None,None,:]
def pt(x,y):return vt(elt(x=x),elt(x=y))
def sv(x):return x[None,None,None,None,:]
def up(v,dims):
    for axis,sz in enumerate(dims,1):
        while v.shape[axis]<sz:
            sh=list(v.shape);sh[axis]+=2;new=np.zeros(sh,dtype=object)
            ii=[slice(None)]*v.ndim;ii[axis]=slice(0,-2);new[tuple(ii)]+=v
            ii[axis]=slice(2,None);new[tuple(ii)]+=v;v=new
        assert v.shape[axis]==sz
    return v
def add(v,w,sg=1):
    dims=tuple(max(s,t) for s,t in zip(v.shape[1:4],w.shape[1:4]))
    return up(v,dims)+sg*up(w,dims)
def subc(v,c):return add(v,sv(elt(x=c)),-1)
def quad(c,s,q):return [(c,s),(-s,c),(-c,-s),(s,-c)][q%4]
def matrix(q,sg):
    def m(c,s):
        a,b=quad(c,s,q),quad(c,s,q+1)
        return np.array([a,[sg*b[0],sg*b[1]]],dtype=object)
    z=m(1,0);return (z,2*m(0,1),-z)
def rot(v,mat,axis,rev=False):
    sh=list(v.shape);sh[axis]+=2;out=np.zeros(sh,dtype=object)
    for i,r in enumerate(mat):
        ix=[slice(None)]*v.ndim;ix[axis]=slice(i,i+v.shape[axis])
        out[tuple(ix)]+=np.einsum('ij,jabcl->iabcl',r.T if rev else r,v)
    return out
def box(X):return [F*subc(X[0:1],F),-F*X[0:1],F*subc(X[1:2],F),-F*X[1:2]]
def host(X):
    x,y=X[0:1],X[1:2]
    return [-F*y,subc(SF*x+F*y,F*HF),subc(-SF*x+F*y,F*HF)]
def bpchange(v,axis):
    d=v.shape[axis]-1;L=lcm(*[comb(d,j) for j in range(d+1)])
    A=np.array([[comb(i,j)*(L//comb(d,j)) if j<=i else 0 for j in range(d+1)] for i in range(d+1)],dtype=object)
    y=np.moveaxis(v,axis,0)
    return np.moveaxis((A@y.reshape(d+1,-1)).reshape(y.shape)//L,0,axis)
def encode(row):
    arr=np.array([up(subc(v,64*F),tuple(2*i+1 for i in ms))[0] for v in row])
    for axis in range(1,4):arr=bpchange(arr,axis)
    assert F*F%H==0
    arr//=F*F//H
    assert int(abs(arr).max())<3*10**10
    return arr.astype(np.int64)
P=vt(elt(0),elt(1));B=vt(elt(2),elt(3));offset=vt(elt(4),elt(5))
s,z,rho,t1,t2,t,w=[elt(i) for i in range(6,13)]
V,W,Z=pt(0,HF),pt(-RF,0),pt(RF,0)
switch=vt(w,zz)
def turn0(X):return add(pt(F,F),X[::-1].copy(),-1)
def turn1(X):return np.concatenate((X[0:1],-subc(X[1:2],F)),axis=0) if X.shape[1:4]==(1,1,1) else add(np.stack((X[0],-X[1])),pt(0,F))
def blocks(ql,qu,sign,far,lsg,mode):
    assert ql in range(4) and qu in range(4) and sign in (-1,1)
    mats=[matrix(0,1),matrix(ql,lsg),matrix(qu,sign)]
    def f0(X):return add(rot(X,mats[0],1),offset,-1)
    def ir(Y):return rot(add(Y,offset),mats[0],1,True)
    def f1(X):return rot(add(X,P,-1),mats[1],2)
    def g1(Y):return add(P,rot(Y,mats[1],2,True))
    def f2(X):return rot(add(X,B,-1),mats[2],3)
    def g2(Y):return add(B,rot(Y,mats[2],3,True))
    fr=[lambda X:turn0(f0(X)),lambda X:turn1(f1(X)),f2]
    inv=[lambda Y:ir(turn0(Y)),lambda Y:g1(turn1(Y)),g2]
    ff=[f0,f1,f2]
    def take(l,X):return box(ff[l](X))
    X=ir(vt(oo,zz)); T=ir(vt(oo,oo-s));E=ir(vt(oo-z,zz));Rr=ir(vt(rho,zz))
    Aw=ir(vt(zz,t1)); Bw=ir(vt(zz,t2))
    loEnd=g1(vt(oo,zz));loW=g1(vt(zz,oo-t));loE=g1(vt(oo,oo-z))
    upW=g2(vt(zz,t));upB=g2(vt(s,zz))
    rows=take(0,V)
    for v0 in (X,T,E,Rr,Aw,Bw):rows+=host(v0)
    for v0,j in ((T,1),(E,0),(Rr,1),(Aw,2),(Bw,0)):
        rr=host(v0)[j];rows+=[rr,-rr]
    for key,v0 in [('p',P),('end',loEnd),('Zw',loW),('Ze',loE),('b',B),('Ww',upW),('Wb',upB)]:
        rows+=host(v0)
        if key!=mode[:2]:rows+=take(0,v0)
    for v0 in (Z,switch,X,T,E):rows+=take(1,v0)
    for v0 in (W,switch,Aw,Bw):rows+=take(2,v0)
    rows+=take(0,switch)
    if far:rows+=take(2,E)
    tr=(1 if mode[0]=='Z' else 2); oth=3-tr
    facet=0 if mode[:2] in ('Zw','Ze','Ww') else 1
    edgeval=F if mode[:2]=='Ze' else 0
    tip=Z if tr==1 else W
    ll=F*subc(fr[tr](tip)[facet:facet+1],edgeval)
    rows+=[ll,-ll]
    # Exact true side switch at the forward foreign corner.
    K0=P if mode[:2]=='Zw' else (loEnd if mode[:2]=='Ze' else B)
    slope=mode[-1]=='v'
    trailing=0 if slope else oth
    end=V if slope else (W if tr==1 else Z)
    rows+=take(trailing,K0)
    side=(1 if tr==1 else 2) if slope else 0
    ll=host(K0)[side];rows.extend([ll,-ll])
    for lab,tip,ds in [(0,V,[(-F//2,-SF//2),(F//2,-SF//2)]),
                       (1,Z,[(-F,0),(-F//2,SF//2)]),
                       (2,W,[(F,0),(F//2,SF//2)])]:
        for ax,ay in ds:rows+=take(lab,add(tip,pt(9*ax//100,9*ay//100)))
    rows+=[-F*subc(sv(s),39*F//100)]
    sa=rot(pt(F,0),mats[0],1,True)[1:2]
    rows+=[F*subc(sa,F//2),-F*subc(sa,42*F//100)]
    groups=[]
    # Each entry is a disjunction of conjunctions of rows <=0.
    def cap(k,Y):
        hs=host(Y)
        return [F*f0(Y)[1:2],hs[0],hs[1]] if k==1 else [F*f0(Y)[0:1],hs[0],hs[2]]
    verts={1:(Z,E,Rr),2:(W,Aw,Bw)}
    arcs=[(1,1,F,(P,loEnd)),(2,0,0,(B,upW)),(2,1,0,(B,upB))]
    def line(abc,Y):
        donor,coord,off,_=abc
        return F*subc(fr[donor](Y)[coord:coord+1],off)
    for ia,abc in enumerate(arcs):
        if (ia==1 and mode[:2]=='Ww') or (ia==2 and mode[:2]=='Wb'):continue
        loc=[cap(1,inv[1](fr[0](v0))) for v0 in abc[3]]
        aa=[[-cl[j] for cl in loc] for j in range(3)]
        ls=[line(abc,inv[0](fr[1](v0))) for v0 in verts[1]]
        groups.append(aa+[ls,[-q for q in ls]])
    for other in (1,2): # a closed trailing source arm cannot enter any other target open cap
        if other==trailing:continue
        ll=[cap(other,inv[other](fr[trailing](h))) for h in (K0,end)]
        opts=[[-c0[k] for c0 in ll] for k in range(3)]
        vv=[host(inv[trailing](fr[other](j)))[side] for j in verts[other]]
        groups.append(opts+[vv,[-t for t in vv]])
    if not far:
        for abc in arcs[1:]:
            ls=[line(arcs[0],v0) for v0 in abc[3]]
            ls2=[line(abc,v0) for v0 in arcs[0][3]]
            groups.append([ls,[-q for q in ls],ls2,[-q for q in ls2]])
    aa=[]
    for a,b in [(1,2),(2,1)]:
        cs=[cap(b,inv[b](fr[a](v0))) for v0 in verts[a]]
        aa.extend([[-cl[j] for cl in cs] for j in range(3)])
    groups.append(aa)
    for tnum in range(1,4):
        samp=g1(pt(tnum*F//4,0));aa=[]
        for other in (1,2):
            v0=inv[other](fr[0](samp));hs=host(v0)
            aa.append(hs+take(0,v0))
            aa.extend([hs+[-hh] for hh in hs])
        groups.append(aa)
    for x,y in ((F//4,3*F//4),(3*F//4,F//4)):
        groups.append([host(gi(pt(x,y))) for gi in inv])
    for a,b,c in ((1,1,2),(0,2,2),(2,0,2)):
        samp=pt((c-b)*RF//4,a*HF//4)
        groups.append([take(lab,samp) for lab in range(3)])
    ids=[];count=len(rows)
    for grp in groups:
        alts=[]
        for conj in grp:
            alts.append(np.arange(count,count+len(conj))); count+=len(conj)
        ids.append(alts)
    a0=np.arange(len(rows)); rows=rows+[v0 for grp in groups for conj in grp for v0 in conj]
    return encode(rows),a0,ids
LO0=np.array([-13,0,-13,0,-8,2,6,14,16,3,0,8,-13],dtype=np.int64)
HI0=np.array([13,22,13,22,-3,5,16,16,18,9,1,15,13],dtype=np.int64)
WABS=np.array([1,2,1,2,1,1,1,1,2,1,1,1,1],dtype=np.int64)
weights=np.einsum('a,b,c->abc',*[np.array([comb(2*m,i) for i in range(2*m+1)],dtype=float)/(4**m) for m in ms])
def split(Y,axis):
    r=np.moveaxis(Y,axis,0);mm=r;left=np.empty_like(r);right=np.empty_like(r)
    left[0]=mm[0];right[-1]=mm[-1]
    for i in range(1,len(r)):
        mm=(mm[:-1]+mm[1:])//2
        left[i]=mm[0];right[-i-1]=mm[-1]
    return np.moveaxis(left,0,axis),np.moveaxis(right,0,axis)
def nth(A,axis,num,k):
    for j in reversed(range(k)):A=split(A,axis)[(num>>j)&1]
    return A
def check(args):
    ql,qu,sg,far,lsg,mode,lock,ix0=args
    A,root,groups=blocks(ql,qu,sg,far,lsg,mode)
    LO=LO0.copy();HI=HI0.copy()
    if far:LO[7]=16
    if mode[:2]=='Zw':LO[11]=0
    if mode[0]=='W':HI[11]=16
    bounds=list(zip(LO/16.,HI/16.))+[(None,None)]
    answer=[0,0,0,0]
    def cell(A,dep,idx):
        depth=sum(dep)
        answer[0]+=1;answer[1]=max(answer[1],depth)
        M=np.einsum('rabcl,abc->rl',A,weights)/H
        votes=np.zeros(3)
        def go(ix,unused,dleft):
            aa=M[ix]; Ab=np.c_[aa[:,:N],-np.ones(len(ix))]
            lp=linprog([0]*N+[1],A_ub=Ab,b_ub=-aa[:,N],bounds=bounds,method='highs',options={'threads':1})
            answer[2]+=1
            if not lp.success:
                lp=linprog([0]*N+[1],A_ub=Ab,b_ub=-aa[:,N],bounds=bounds,method='highs-ipm',options={'threads':1,'presolve':False})
            if not lp.success:return False
            if lp.fun>1e-8:
                dw=np.maximum(0,np.rint(-lp.ineqlin.marginals*10**6))
                if np.isfinite(dw).all() and dw.max()<=1000020:
                    ww=dw.astype(np.int64);ss=ww>0; wt=sum(int(z) for z in ww[ss])
                    if 0<wt<=1000020:
                        vv=np.einsum('r,rabcl->abcl',ww[ss],A[ix[ss]])
                        X=vv[...,:N];ext=np.where(X>=0,LO,HI)
                        low=vv[...,N]+((X//16)*ext+((X%16)*ext)//16).sum(axis=3)
                        er=2+sum(2*m*d for m,d in zip(ms,dep))
                        if low.min()>wt*er*(1+int(WABS.sum())):return True
                        est=np.array([int(np.ptp(low,axis=j).max()) for j in range(3)],dtype=float)
                        if est.max()>0:votes[:]+=est/est.max()
            if dleft<=0 or not unused:return False
            cand=M[:,:N]@lp.x[:N]+M[:,N]
            qs={i:[float(cand[ii].max()) for ii in groups[i]] for i in unused}
            gi=max(unused,key=lambda i:min(qs[i]))
            if min(qs[gi])<=1e-8:return False
            rem=[i for i in unused if i!=gi]
            for j in sorted(range(len(groups[gi])),key=lambda j:qs[gi][j]):
                if not go(np.r_[ix,groups[gi][j]],rem,dleft-1):return False
            return True
        budget=1 if depth<13 else 2 if depth<21 else 3 if depth<26 else 5
        if go(root,list(range(len(groups))),budget):
            answer[3]+=1;return
        if depth>=48:raise RuntimeError(('OPEN',args,dep,idx))
        free=[j for j in range(3) if j!=lock]
        if max(dep[j] for j in free)-min(dep[j] for j in free)<9 and max(votes[j] for j in free)>0:
            dim=max(free,key=lambda j:votes[j]*.96**dep[j])
        else:dim=min(free,key=lambda j:dep[j]+(0,.0,.2)[j])
        halves=split(A,dim+1)
        for bit,half in enumerate(halves):
            dp=list(dep);ip=list(idx);dp[dim]+=1;ip[dim]=2*ip[dim]+bit
            cell(half,dp,ip)
    A=nth(A,lock+1,ix0,12)
    for jj in [7,8]:
        dp=[5,0,0];dp[lock]=12
        ids=[jj,0,0];ids[lock]=ix0
        cell(nth(A,1,jj,5),dp,ids)
    assert answer[0]==2*answer[3]-2
    return args,answer
def main():
    far='--far' in sys.argv;jobs=1;pars=[];mode='ALL'
    for v in sys.argv[1:]:
        if v.startswith('--mode='):mode=v.split('=')[1];continue
        if v=='--far':continue
        if v.startswith('--jobs='):jobs=int(v.split('=')[1]);continue
        pars.append(int(v))
    assert jobs>0 and len(pars) in (0,3)
    # Exact 4096-wide dyadic cells for tan(15 deg), tan(30 deg).
    quo=1<<12; a15=2*quo-isqrt(3*quo**2)-1; a30=isqrt(quo**2//3)
    choices=[('Zwv',1,2,1,a15),('Zev',1,0,-1,a15),('Wwv',2,3,-1,a30),('Wwb',2,1,1,0),('Wbv',2,2,1,a30),('Wbb',2,2,-1,0)]
    args=[]
    for md,lock,q0,ps,ind in choices:
        if mode!='ALL' and md!=mode:continue
        for q,sg in product(range(4),(-1,1)):
            argv=(q0,q,sg,far,ps,md,lock,ind) if lock==1 else (q,q0,ps,far,sg,md,lock,ind)
            if not pars or [q,sg,ind]==pars:args.append(argv)
    assert args
    if jobs==1:
        data=[]
        for a in args:
            z=check(a); print(*z,flush=True);data.append(z)
    else:
        from multiprocessing import Pool
        with Pool(jobs) as pool:
            data=[]
            for z in pool.imap_unordered(check,args):
                print(*z,flush=True);data.append(z)
    assert len(data)==len(args)
    print('ALL',len(data),'roots',sum(d[1][0] for d in data),'boxes',sum(d[1][3] for d in data),'certified leaves, max depth',max(d[1][1] for d in data),'unresolved 0',flush=True)
if __name__=='__main__':main()
