from fan_models import *
from scipy.optimize import least_squares
from scipy.sparse import csr_matrix
from scipy.sparse.csgraph import maximum_flow
import time

def angle_feasible(A,B,p,ps,convex=True):
    aa,bb=len(A['angles']),len(B['angles']); edges=[(v,w) for i,j in enumerate(p) for v,w in zip(A['pieces'][i][0],[B['pieces'][j][0][k] for k in ps[i]])];N=2*len(edges)+1
    C=np.zeros((aa+bb+2,aa+bb+2),dtype=np.int64);a,b=aa+bb,aa+bb+1
    for i,ang in enumerate(A['angles']):C[a,i]=ang*N-sum(v==i for v,w in edges)
    for j,ang in enumerate(B['angles']):C[aa+j,b]=ang*N-sum(w==j for v,w in edges)
    for i,j in edges:C[i,aa+j]+=(180 if convex else 360)*N-2
    return maximum_flow(csr_matrix(C),a,b).flow_value==C[a].sum()

def linear_feasible(mat,n,a):
    M=np.array(mat);k=M.shape[1];rhs=np.array([a]*n+[1]*(len(mat)-n));
    ans=linprog(np.r_[np.zeros(k),-1.],A_ub=np.c_[-np.eye(k),np.ones(k)],b_ub=np.zeros(k),A_eq=np.c_[M,np.zeros(len(M))],b_eq=rhs,bounds=[(0,2)]*k+[(0,None)],method='highs')
    return ans.success and ans.x[-1]>1e-8

def polygon(n,side):
    t=np.arange(n)*2*np.pi/n;return side/(2*np.sin(np.pi/n))*np.c_[np.cos(t),np.sin(t)]

def affine(A,verts,offset,total):
    B=A['B'];num=2+sum(k!=0 for j,k in B);o=np.zeros((len(B)+1,2));M=np.zeros((len(B)+1,2,total));j0=offset+2
    for i,(j,k) in enumerate(B):
        o[i]=verts[j]
        if k:M[i,:,j0]=verts[(j+1)%len(verts)]-verts[j];j0+=1
    M[-1,0,offset]=1;M[-1,1,offset+1]=1
    return o,M

def known_chords(a,b,p,ps,va,vb):
    for i,j in enumerate(p):
        x,y=a['pieces'][i][0],b['pieces'][j][0];y=[y[k] for k in ps[i]]
        for k,l in combinations_with_replacement(range(len(x)),2):
            if k==l:continue
            if all(i in a['tip_ids'] for i in [x[k],x[l]]) and all(i in b['tip_ids'] for i in [y[k],y[l]]):
                x0,x1=[va[a['B'][i][0]] for i in [x[k],x[l]]];y0,y1=[vb[b['B'][i][0]] for i in [y[k],y[l]]]
                if abs(np.dot(x0-x1,x0-x1)-np.dot(y0-y1,y0-y1))>1e-8:return False
    return True

def quadratics(a,b,p,ps,va,vb):
    na=2+sum(k!=0 for j,k in a['B']);nb=2+sum(k!=0 for j,k in b['B']);N=na+nb;A,AM=affine(a,va,0,N);B,BM=affine(b,vb,na,N)
    sa,sm,ta,tm=[],[],[],[]
    for i,j in enumerate(p):
        x,y=a['pieces'][i][0],b['pieces'][j][0];y=[y[k] for k in ps[i]]
        for k,l in combinations_with_replacement(range(len(x)),2):
            if k==l:continue
            sa.append(A[x[k]]-A[x[l]]);sm.append(AM[x[k]]-AM[x[l]]);ta.append(B[y[k]]-B[y[l]]);tm.append(BM[y[k]]-BM[y[l]])
    so=np.array(sa);SM=np.array(sm);to=np.array(ta);TM=np.array(tm);quad=np.einsum('mki,mkj->mij',SM,SM)-np.einsum('mki,mkj->mij',TM,TM);lin=2*(np.einsum('mk,mki->mi',so,SM)-np.einsum('mk,mki->mi',to,TM));const=np.einsum('mk,mk->m',so,so)-np.einsum('mk,mk->m',to,to)
    quad/=4;lin/=4;const/=4
    fun=lambda x:np.einsum('mij,i,j->m',quad,x,x)+lin@x+const
    jac=lambda x:2*np.einsum('mij,j->mi',quad,x)+lin
    return fun,jac,(A,AM,B,BM),na,nb

def initial(A,v,rng):
    c=rng.dirichlet(np.ones(len(v)))@v;f=[]
    for j in range(len(v)):
        k=sum(i==j and l!=0 for i,l in A['B']);f.extend(sorted(rng.uniform(.05,.95,k)))
    return np.r_[c,f]

def valid(A,pts,verts,eps=1e-5):
    E=np.roll(verts,-1,axis=0)-verts;d=pts[-1]-verts
    if np.min(E[:,0]*d[:,1]-E[:,1]*d[:,0])<eps:return False
    for v in range(len(verts)):
        idx=[i for i,(j,k) in enumerate(A['B']) if j==v]+[A['tip_ids'][(v+1)%len(verts)]]
        if min(np.linalg.norm(pts[i]-pts[j]) for i,j in zip(idx,idx[1:]))<eps:return False
        if any(np.dot(pts[j]-pts[i],E[v])<eps for i,j in zip(idx,idx[1:])):return False
    for v,e in A['pieces']:
        q=pts[list(v)];ed=np.roll(q,-1,axis=0)-q;turn=ed[:,0]*np.roll(ed,-1,axis=0)[:,1]-ed[:,1]*np.roll(ed,-1,axis=0)[:,0];
        if min(turn)<eps:return False
    return True

def run(n):
    data=np.load('fan'+str(n)+'.npy',allow_pickle=True);a=np.sqrt(6) if n==3 else np.sqrt(3*np.sqrt(3)/2);va,vb=polygon(n,a),polygon(6,1);tot=Counter();best=(np.inf,None);rng=np.random.default_rng(20261211);start=time.time();models=[]
    for A,B,p,ps,mat,classes in data:
        if not angle_feasible(A,B,p,ps):continue
        tot['positive_angles']+=1
        if not linear_feasible(mat,n,a):continue
        tot['positive_lengths_float']+=1
        if not known_chords(A,B,p,ps,va,vb):continue
        tot['chords_float']+=1;models.append((A,B,p,ps,mat,classes))
    print(n,tot,'seconds',time.time()-start,flush=True)
    for k,(A,B,p,ps,mat,classes) in enumerate(models):
        fun,jac,M,na,nb=quadratics(A,B,p,ps,va,vb);Ao,AM,Bo,BM=M
        for _ in range(3):
            x0=np.r_[initial(A,va,rng),initial(B,vb,rng)]
            q=least_squares(fun,x0,jac=jac,max_nfev=70,ftol=1e-10,gtol=1e-10,xtol=1e-10)
            err=np.max(np.abs(q.fun));x=q.x;ap=Ao+AM@x;bp=Bo+BM@x;ok=valid(A,ap,va) and valid(B,bp,vb)
            tot['fits']+=1
            if ok:
                tot['valid_fits']+=1
                if err<best[0]:best=(err,(A['slots'],B['slots'],p,ps,x.tolist()));print('best',n,k,best,flush=True)
            if err<1e-8:
                tot['low_residual_any']+=1
                if ok:tot['low_residual_valid']+=1;print('CANDIDATE',n,k,best,flush=True)
    print('FINAL',n,tot,'best',best,'seconds',time.time()-start,flush=True)
if __name__=='__main__':
 import sys
 for n in map(int,sys.argv[1:]):run(n)
