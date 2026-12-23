"""Exclude the true-corner/actual-remote residual for the triangle and square.
For sole adjacent run: python check_one_remote_true_corner_terminal.py --jobs=3
For the additional far mark, top domino: add --far. The far/west pair is
excluded by the double half-hole argument, not by this program.
Optional remaining arguments: top_flag own_c_flag [lower_quadrant sign].
Only exact integer Bernstein/Farkas lower bounds close a cell.
"""
import sys, warnings, os
from itertools import product
from math import comb, lcm, isqrt
os.environ['OPENBLAS_NUM_THREADS']='1';os.environ['OMP_NUM_THREADS']='1';os.environ['MKL_NUM_THREADS']='1'
import numpy as np
from scipy.optimize import linprog, OptimizeWarning
warnings.filterwarnings('ignore',category=OptimizeWarning)
F=1<<18; H=1<<21; N=13; ms=(2,2,2)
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
def blocks(ql,sg,far,tp,pc):
    # tp=1: lower on top (C,F), W's foreign U=O; tp=0: lower on west (O,C), U=F.
    # pc=1: W's own apex c, pc=0: own C.
    qo,sw={(1,1):(2,1),(1,0):(3,-1),(0,1):(1,-1),(0,0):(0,1)}[tp,pc]
    mats=[matrix(0,1),matrix(ql,sg),matrix(qo,sw)]
    Qown=pt(F,0) if pc else pt(0,F)
    U=pt(0,0) if tp else pt(F,F)
    def f0(X):return add(rot(X,mats[0],1),offset,-1)
    def ir(Y):return rot(add(Y,offset),mats[0],1,True)
    def f1(X):return rot(add(X,P,-1),mats[1],2)
    def g1(Y):return add(P,rot(Y,mats[1],2,True))
    def f2(X):return add(Qown,rot(add(X,W,-1),mats[2],3))
    def g2(Y):return add(W,rot(add(Y,Qown,-1),mats[2],3,True))
    inv1=(lambda Y:g1(turn1(Y))) if tp else (lambda Y:g1(Y[::-1]))
    fw1=(lambda X:turn1(f1(X))) if tp else (lambda X:f1(X)[::-1])
    fr=[lambda X:turn0(f0(X)),fw1,f2];inv=[lambda Y:ir(turn0(Y)),inv1,g2]
    def take(l,X):return box((f0,f1,f2)[l](X))
    X=ir(vt(oo,zz));T=ir(vt(oo,oo-s));E=ir(vt(oo-z,zz));Rr=ir(vt(rho,zz));Aw=ir(vt(zz,t1));Bw=ir(vt(zz,t2))
    H1=g1(pt(F,0)); K0=pt(-RF+F//2,SF//2)
    rows=take(0,V)
    for v0 in (X,T,E,Rr,Aw,Bw):rows+=host(v0)
    for v0,j in ((T,1),(E,0),(Rr,1),(Aw,2),(Bw,0),(K0,2)):
        hrow=host(v0)[j];rows+=[hrow,-hrow]
    for v0 in (P,H1,K0):rows+=host(v0)+take(0,v0)
    for v0 in (Z,switch,X,T,E):rows+=take(1,v0)
    for v0 in (W,switch,Aw,Bw):rows+=take(2,v0)
    rows+=take(0,switch)
    if far:rows+=take(2,E)
    def bar(lab,qi,qf):
        a,b=inv[lab](qi),inv[lab](qf)
        for xx in [a,b]:rows.extend(host(xx)+take(0,xx))
        # returns to an open cap test use the original S chart; line labels per face supplied below.
    if tp:
        gx=vt(zz,t)
        if pc: # single switch on the west; contains the top-left lower half-hook if t<=1/2.
            bar(1,pt(0,F),gx); bar(2,pt(0,0),gx)
        elif not far: # Z's exclusive arc at F cannot reach bottom; W covers its genuine prefix.
            bar(2,pt(0,0),vt(s,zz))
        bar(1,vt(oo,z),pt(F,F))
    else:
        # W cone from either c or C misses [O,1/2] bottom. So s<=1/2 or a forbidden Z hook.
        rows.append(F*subc(sv(s),F//2));bar(1,pt(0,0),vt(s,zz))
        if pc: # W exclusive near c on east, and source i must be exclusive somewhere on bottom.
            # i's exclusive arc trapped on bottom between O and shared c: top has an ordinary W/Z switch.
            gtop=vt(t,oo);bar(1,pt(0,F),gtop);bar(2,gtop,pt(F,F))

    # Source aperture triangles; all closed subsets of respective actual material.
    tips=[]
    for lab,tip,ds in [(0,V,[(-F//2,-SF//2),(F//2,-SF//2)]),
                       (1,Z,[(-F,0),(-F//2,SF//2)]),
                       (2,W,[(F,0),(F//2,SF//2)])]:
        vv=[tip]
        for ux,uy in ds:
            xx=add(tip,pt(9*ux//100,9*uy//100));vv.append(xx);rows+=take(lab,xx)
        tips.append(vv)
    rows.append(-F*subc(sv(s),(50 if far else 39)*F//100))
    sa=rot(pt(F,0),mats[0],1,True)[1:2]
    rows+=[F*subc(sa,F//2),-F*subc(sa,42*F//100)]
    # Both transferred source arms of the W switch belong to the indicated colors.
    # 'vertices + support-line function' for each closed arm; the line is evaluated in its ORIGINAL source coordinates.
    lh=lambda y:F*f1(y)[1:2]
    lv=lambda y:host(y)[2]
    l0=lambda y:F*f0(y)[1:2]
    l1=lambda y:F*subc(f0(y)[0:1],F)
    la=lambda y:F*f0(y)[0:1]
    ls=[(0,(P,H1),lh,'H'),(0,(V,K0),lv,'TR'),(2,(W,K0),lv,'LEAD'),(1,(T,X),l1,'BOT'),(1,(X,E),l0,'EAST'),(2,(Aw,Bw),la,'UP')]
    # Additional true owned target rim intervals whose corresponding inverse is in A_i.
    def lineQ(lab,coord,cst):
        return lambda xx:F*subc(fr[lab](xx)[coord:coord+1],cst)
    if tp:
        if pc:
            ls.extend([(0,(P,inv[1](vt(zz,t))),lineQ(1,0,0),'Z-west'),(0,(K0,inv[2](vt(zz,t))),lineQ(2,0,0),'W-west')])
        elif not far:
            ls.append((0,(K0,inv[2](vt(s,zz))),lineQ(2,1,0),'W-bottom'))
        ls.append((0,(inv[1](vt(oo,z)),H1),lineQ(1,0,F),'Z-east'))
    else:
        ls.append((0,(P,inv[1](vt(s,zz))),lineQ(1,1,0),'Z-bottom'))
        if pc:
            ls.extend([(0,(H1,inv[1](vt(t,oo))),lineQ(1,1,F),'Z-top'),(0,(inv[2](vt(t,oo)),K0),lineQ(2,1,F),'W-top')])
    def cap(k,Y):
        hs=host(Y)
        if k==1:return [F*f0(Y)[1:2],hs[0],hs[1]]
        if k==2:return [F*f0(Y)[0:1],hs[0],hs[2]]
        return [hs[1],hs[2],F*subc(-Y[1:2],-(HF-9*SF//200))]
    verts={0:tips[0],1:(Z,E,Rr),2:(W,Aw,Bw)}
    # A small true remote tip triangle: exact chord level h-.09*sqrt(3)/2.
    groups=[]
    for frid,ends,line,name in ls:
        for other in (1,2,0):
            if other==frid:continue
            crows=[cap(other,inv[other](fr[frid](xx))) for xx in ends]
            opts=[[-cc[k] for cc in crows] for k in range(3)]
            ll=[line(inv[frid](fr[other](xx))) for xx in verts[other]]
            groups.append(opts+[ll,[-q for q in ll]])
    # Disjoint interiors of the forced open packets in each respective transferred chart.
    for i,j in ((1,2),(1,0),(0,2)):
        opts=[]
        for b,a in [(j,i),(i,j)]:
            crows=[cap(b,inv[b](fr[a](xx))) for xx in verts[a]]
            opts.extend([[-zzr[k] for zzr in crows] for k in range(3)])
        groups.append(opts)
    for nn in (1,2,3):
        v0=g1(pt(nn*F//4,0));opts=[]
        for other in (1,2):
            xx=inv[other](fr[0](v0));hs=host(xx)
            opts.append(hs+take(0,xx));opts.extend([hs+[-hh] for hh in hs])
        groups.append(opts)
    # On a fixed target side the Z mask must return to D_i; W does so as well
    # except on its tangent side. Pass to closure from ordinary points avoiding
    # the finitely many true source-rim intersection lines in nonaligned slots.
    Wface={(1,1):0,(1,0):3,(0,1):1,(0,0):2}[tp,pc]
    for edge in range(4):
        if edge==Wface:continue
        for num in range(9):
            t0=F*num//8
            q=[pt(t0,0),pt(F,t0),pt(t0,F),pt(0,t0)][edge]
            groups.append([host(inv[0](q)),host(inv[1](q))+take(0,inv[1](q)),host(inv[2](q))+take(0,inv[2](q))])
    # Fixed genuine source and target solid probes. No labels selected in advance.
    for den,pairs in [(4,[(0,0),(0,2),(1,0),(1,3),(2,0),(2,2),(2,4),(3,1),(4,2),(4,4)])]:
        for x,y in pairs:
            groups.append([host(gi(pt(F*x//den,F*y//den))) for gi in inv])
    for a in range(5):
        for b in range(5-a):
            c=4-a-b
            if 4 in (a,b,c):continue
            probe=pt((c-b)*RF//4,a*HF//4)
            groups.append([take(i,probe) for i in range(3)])
    ids=[];count=len(rows)
    for grp in groups:
        alts=[]
        for conj in grp:alts.append(np.arange(count,count+len(conj)));count+=len(conj)
        ids.append(alts)
    a0=np.arange(len(rows));rows=rows+[v0 for grp in groups for cc in grp for v0 in cc]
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
    ql,sg,far,tp,pc=args;lock=2;ix0=isqrt((1<<24)//3)
    A,root,groups=blocks(ql,sg,far,tp,pc)
    LO=LO0.copy();HI=HI0.copy()
    for jj in (2,3):LO[jj]=HI[jj]=0
    if tp and pc:LO[11]=8;HI[11]=16
    elif not tp and pc:LO[11]=0;HI[11]=8
    else:LO[11]=HI[11]=0
    if far:LO[7]=16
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
    jobs=1;opts=[];far='--far' in sys.argv
    for z0 in sys.argv[1:]:
        if z0=='--far':continue
        if z0.startswith('--jobs='):jobs=int(z0.split('=')[1]);continue
        opts.append(int(z0))
    assert len(opts) in (0,2,4)
    args=[(q,sg,far,tp,pc) for tp,pc,q,sg in product((1,0),(1,0),range(4),(-1,1)) if (not far or tp) and (not opts or [tp,pc,q,sg][:len(opts)]==opts)]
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
