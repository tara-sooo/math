from itertools import combinations_with_replacement, permutations, product
from collections import Counter,defaultdict
from fractions import Fraction
import numpy as np
from scipy.optimize import least_squares,linprog
from scipy.sparse import csr_matrix
from scipy.sparse.csgraph import maximum_flow
from shapely.geometry import Polygon
from shapely.ops import unary_union
import json,sys

def matchings(x):
 if not x:yield [];return
 for j in range(1,len(x),2):
  for a in matchings(x[1:j]):
   for b in matchings(x[j+1:]):yield [(x[0],x[j])]+a+b

def templates(k):
 if k=='F':yield [[0,1,2,3]],[]
 if k=='T':
  for i in range(2):yield [[i,(i+1)%4],[(i+2)%4,(i+3)%4]],[]
 if k=='M':
  for i in range(5):yield [[j for j in range(5) if j not in (i,(i+1)%5)]],[(i,(i+1)%5)]
 if k=='C':
  for c in matchings(list(range(6))):yield [],c

def gen(n,k):
 # B prefix: add one nonflat bend to any one internal seam of the indicated forest/cycle.
 if k.startswith('B'):
  for a in gen(n,k[1:]):
   N=a['N'];internal=set(e for f,es in a['pieces'] for e in es if e>=N)
   for cut in sorted(internal):
    faces=[];v=len(a['angles'])
    for f,es in a['pieces']:
     ff=[]
     for p,e in zip(f,es):
      ff.append(p)
      if e==cut:ff.append(v)
     faces.append(ff)
    yield finish(n,k,a['slots'],a['B'],a['ends'],a['tip_ids'],faces,a['centers']+1)
  return
 nr=dict(F=4,T=4,M=5,C=6,Y=3,D=2)[k]
 for slots in combinations_with_replacement(range(2*n),nr):
  if any(slots.count(i)>1 for i in slots if not i%2):continue
  if slots!=min(tuple(sorted((i+2*t)%(2*n) for i in slots)) for t in range(n)):continue
  if n==3 and not all(2*i+1 in slots for i in range(3)):continue
  B=[];ends=[];tips=[]
  for j in range(n):
   tips.append(len(B));B.append((j,0))
   if 2*j in slots:ends.append(len(B)-1)
   for l in range(slots.count(2*j+1)):ends.append(len(B));B.append((j,l+1))
  N=len(B);sides=[tuple(i for i,(j,l) in enumerate(B) if j==q) for q in range(n)]
  if k in ('Y','D'):
   arcs=[[j%N for j in range(a,b+(N if b<a else 0)+1)] for a,b in zip(ends,ends[1:]+ends[:1])]
   if k=='Y':faces=[arc+[N+(i+1)%3,N+i] for i,arc in enumerate(arcs)]+[[N,N+1,N+2]];c=3
   else:faces=[arcs[0]+[N+2,N+1,N],arcs[1]+[N,N+3,N+2],[N,N+1,N+3],[N+1,N+2,N+3]];c=4
   a=finish(n,k,slots,B,ends,tips,faces,c)
   if a:yield a
   continue
  for groups,cp in templates(k):
   chords=[(ends[a],ends[b]) for a,b in cp];faces=[list(range(N))];good=True
   for a,b in chords:
    if any(a in set(s)|{tips[(j+1)%n]} and b in set(s)|{tips[(j+1)%n]} for j,s in enumerate(sides)):good=False;break
    f=next((f for f in faces if a in f and b in f),None)
    if f is None:good=False;break
    i,j=sorted([f.index(a),f.index(b)]);faces.remove(f);faces.extend([f[i:j+1],f[j:]+f[:i+1]])
   if not good:continue
   if groups:
    owner={ends[i]:N+j for j,g in enumerate(groups) for i in g};f=next((f for f in faces if all(i in f for i in owner)),None)
    if f is None:continue
    faces.remove(f);rr=[i for i in f if i in owner]
    for i,a in enumerate(rr):
     b=rr[(i+1)%len(rr)];ia,ib=f.index(a),f.index(b);arc=f[ia:ib+1] if ib>ia else f[ia:]+f[:ib+1];ca,cb=owner[a],owner[b];faces.append(arc+[cb]+([ca] if ca!=cb else []))
   a=finish(n,k,slots,B,ends,tips,faces,len(groups))
   if a:yield a

def finish(n,k,slots,B,ends,tips,faces,c):
 N=len(B)
 if len(faces)!=4 or any(len(f)<3 for f in faces):return None
 if n==4 and any(tips[i] in f and tips[(i+2)%n] in f for f in faces for i in range(n)):return None
 E={tuple(sorted((i,(i+1)%N))):i for i in range(N)};pieces=[]
 for f in faces:
  es=[]
  for a,b in zip(f,f[1:]+f[:1]):
   z=tuple(sorted((a,b)))
   if z not in E:E[z]=len(E)
   es.append(E[z])
  pieces.append((tuple(f),tuple(es)))
 deg=Counter(v for f,e in pieces for v in f)
 if any(deg[i]!=(2 if i in ends else 1) for i in range(N)):return None
 return dict(n=n,kind=k,slots=slots,B=B,N=N,ends=ends,pieces=pieces,angles=[180*(n-2)//n if l==0 else 180 for j,l in B]+[360]*c,sides=[tuple(i for i,(j,l) in enumerate(B) if j==q) for q in range(n)],tip_ids=tips,centers=c,ne=len(E),degree=dict(deg))

class UF:
 def __init__(self,n):self.p=list(range(n))
 def find(self,i):
  while self.p[i]!=i:self.p[i]=self.p[self.p[i]];i=self.p[i]
  return i
 def union(self,a,b):self.p[self.find(a)]=self.find(b)

def local(A,B,i,j):
 x=A['pieces'][i][0];y=B['pieces'][j][0];k=len(x);ans=[]
 if len(y)!=k:return ans
 for d in [1,-1]:
  for z in range(k):
   q=tuple((z+d*i)%k for i in range(k));w=[y[a] for a in q]
   if sum(a in A['tip_ids'] and b in B['tip_ids'] for a,b in zip(x,w))>1:continue
   ok=True
   for a,b in zip(x,w):
    aa,bb=A['angles'][a],B['angles'][b];da,db=A['degree'][a],B['degree'][b]
    if (da==db==1 and aa!=bb) or (da==1 and db>1 and aa>=bb) or (db==1 and da>1 and bb>=aa):ok=False;break
   if ok:ans.append(q)
 return ans

def angle(A,B,p,ps):
 a,b=len(A['angles']),len(B['angles']);ee=[(v,B['pieces'][j][0][q]) for i,j in enumerate(p) for v,q in zip(A['pieces'][i][0],ps[i])];u=UF(a+b)
 for v,w in ee:u.union(v,a+w)
 sums=Counter()
 for i,x in enumerate(A['angles']):sums[u.find(i)]+=x
 for i,x in enumerate(B['angles']):sums[u.find(a+i)]-=x
 if any(sums.values()):return 0
 N=2*len(ee)+1;C=np.zeros((a+b+2,a+b+2),dtype=np.int64);s,t=a+b,a+b+1
 for i,x in enumerate(A['angles']):C[s,i]=x*N-sum(v==i for v,w in ee)
 for j,x in enumerate(B['angles']):C[a+j,t]=x*N-sum(w==j for v,w in ee)
 for v,w in ee:C[v,a+w]+=360*N-2
 return 2 if maximum_flow(csr_matrix(C),s,t).flow_value==C[s].sum() else 1

def lengthmat(A,B,p,ps):
 a,b=A['ne'],B['ne'];u=UF(a+b)
 for i,j in enumerate(p):
  x,y=A['pieces'][i][1],B['pieces'][j][1];q=ps[i];k=len(q)
  for l,v in enumerate(x):w=y[q[l] if (q[(l+1)%k]-q[l])%k==1 else q[(l+1)%k]];u.union(v,a+w)
 cl=sorted(set(u.find(i) for i in range(a+b)));ind={j:i for i,j in enumerate(cl)};rows=[]
 for shift,C in [(0,A),(a,B)]:
  for side in C['sides']:
   row=[0]*len(cl)
   for v in side:row[ind[u.find(v+shift)]]+=1
   rows.append(row)
 return rows

def rank(mat,n):
 a=[list(map(Fraction,row))+[Fraction(i<n),Fraction(i>=n)] for i,row in enumerate(mat)];k=len(mat[0]);r=0
 for j in range(k):
  s=next((s for s in range(r,len(a)) if a[s][j]),None)
  if s is None:continue
  a[s],a[r]=a[r],a[s];v=a[r][j];a[r]=[x/v for x in a[r]]
  for i in range(r+1,len(a)):
   if a[i][j]:q=a[i][j];a[i]=[x-q*y for x,y in zip(a[i],a[r])]
  r+=1
  if r==len(a):break
 return all(not any(row[-2:]) for row in a[r:])

def lp(mat,n,a):
 M=np.array(mat);k=M.shape[1];rhs=np.array([a]*n+[1]*(len(mat)-n));ans=linprog(np.r_[np.zeros(k),-1.],A_ub=np.c_[-np.eye(k),np.ones(k)],b_ub=np.zeros(k),A_eq=np.c_[M,np.zeros(len(M))],b_eq=rhs,bounds=[(0,2)]*k+[(0,None)],method='highs');return ans.success and ans.x[-1]>1e-8

def polygon(n,side):
 t=np.arange(n)*2*np.pi/n;return side/(2*np.sin(np.pi/n))*np.c_[np.cos(t),np.sin(t)]

def affine(A,verts,offset,total):
 B=A['B'];c=A['centers'];o=np.zeros((len(B)+c,2));M=np.zeros((len(B)+c,2,total));j0=offset+2*c
 for i,(j,k) in enumerate(B):
  o[i]=verts[j]
  if k:M[i,:,j0]=verts[(j+1)%len(verts)]-verts[j];j0+=1
 for j in range(c):M[len(B)+j,0,offset+2*j]=1;M[len(B)+j,1,offset+2*j+1]=1
 return o,M

def quadratic(a,b,p,ps,va,vb):
 na=2*a['centers']+sum(k!=0 for j,k in a['B']);nb=2*b['centers']+sum(k!=0 for j,k in b['B']);N=na+nb;A,AM=affine(a,va,0,N);B,BM=affine(b,vb,na,N);sa,sm,ta,tm=[],[],[],[]
 for i,j in enumerate(p):
  x,y=a['pieces'][i][0],b['pieces'][j][0];y=[y[k] for k in ps[i]]
  for k in range(len(x)):
   for l in range(k+1,len(x)):sa.append(A[x[k]]-A[x[l]]);sm.append(AM[x[k]]-AM[x[l]]);ta.append(B[y[k]]-B[y[l]]);tm.append(BM[y[k]]-BM[y[l]])
 so=np.array(sa);SM=np.array(sm);to=np.array(ta);TM=np.array(tm);Q=(np.einsum('mki,mkj->mij',SM,SM)-np.einsum('mki,mkj->mij',TM,TM))/4;L=(np.einsum('mk,mki->mi',so,SM)-np.einsum('mk,mki->mi',to,TM))/2;C=(np.einsum('mk,mk->m',so,so)-np.einsum('mk,mk->m',to,to))/4
 return lambda x:np.einsum('mij,i,j->m',Q,x,x)+L@x+C,lambda x:2*np.einsum('mij,j->mi',Q,x)+L,(A,AM,B,BM)

def initial(A,v,rng):
 f=[]
 for j in range(len(v)):
  k=sum(i==j and l!=0 for i,l in A['B']);f.extend(sorted(rng.uniform(.05,.95,k)))
 return np.r_[(rng.dirichlet(np.ones(len(v)),size=A['centers'])@v).ravel(),f]

def valid(A,pts,v,eps=1e-5):
 P=Polygon(v);pp=[];E=np.roll(v,-1,axis=0)-v
 for x in pts[A['N']:]:
  z=x-v
  if np.min(E[:,0]*z[:,1]-E[:,1]*z[:,0])<eps:return False
 for j in range(len(v)):
  ids=[i for i,(k,l) in enumerate(A['B']) if k==j]+[A['tip_ids'][(j+1)%len(v)]]
  if any(np.dot(pts[b]-pts[a],E[j])<eps for a,b in zip(ids,ids[1:])):return False
 for ids,_ in A['pieces']:
  q=pts[list(ids)];e=np.roll(q,-1,axis=0)-q;turn=e[:,0]*np.roll(e,-1,axis=0)[:,1]-e[:,1]*np.roll(e,-1,axis=0)[:,0];p=Polygon(q)
  if min(abs(turn))<eps or not p.is_valid or p.area<eps or not p.exterior.is_ccw:return False
  pp.append(p)
 return abs(sum(p.area for p in pp)-P.area)<1e-7 and unary_union(pp).symmetric_difference(P).area<1e-7

def search(n,ka,kb,limit=30,localcap=20000):
 a=np.sqrt(6) if n==3 else np.sqrt(3*np.sqrt(3)/2);va,vb=polygon(n,a),polygon(6,1);rng=np.random.default_rng(303);counts=Counter();best=(float('inf'),None);As=list(gen(n,ka));Bs=list(gen(6,kb));idx=defaultdict(list)
 for b in Bs:idx[tuple(sorted(len(v) for v,e in b['pieces']))].append(b)
 def result(done):return dict(n=n,kinds=[ka,kb],complete=done,models=[len(As),len(Bs)],counts=dict(counts),best=best if best[1] else None)
 for A in As:
  for B in idx[tuple(sorted(len(v) for v,e in A['pieces']))]:
   opts={(i,j):local(A,B,i,j) for i in range(4) for j in range(4)}
   for p in permutations(range(4)):
    oo=[opts[i,j] for i,j in enumerate(p)]
    if not all(oo):continue
    for ps in product(*oo):
     counts['local']+=1
     if counts['local']>localcap:return result(False)
     z=angle(A,B,p,ps)
     if not z:continue
     counts['angle_balance']+=1
     if z<2:continue
     counts['angle_flow']+=1;mat=lengthmat(A,B,p,ps)
     if not rank(mat,n):continue
     counts['rank']+=1
     if not lp(mat,n,a):continue
     counts['lp']+=1;f,jac,(Ao,AM,Bo,BM)=quadratic(A,B,p,ps,va,vb)
     for _ in range(2):
      q=least_squares(f,np.r_[initial(A,va,rng),initial(B,vb,rng)],jac=jac,max_nfev=80,ftol=1e-10,gtol=1e-10,xtol=1e-10);err=float(max(abs(q.fun)));counts['fits']+=1
      if err<1e-8:counts['low_residual']+=1
      if valid(A,Ao+AM@q.x,va) and valid(B,Bo+BM@q.x,vb):
       counts['valid']+=1
       if err<best[0]:best=(err,dict(A=A,B=B,p=p,ps=ps,x=q.x.tolist()))
       if err<1e-8:counts['candidate']+=1;return result(False)
     if counts['lp']>=limit:return result(False)
 return result(True)
if __name__=='__main__':
 n=int(sys.argv[1]);pairs=[x.split(':') for x in sys.argv[2:]];out=[]
 for ka,kb in pairs:
  x=search(n,ka,kb);out.append(x);print(n,ka,kb,x['complete'],x['models'],x['counts'],'best',x['best'][0] if x['best'] else None,flush=True)
 open(f'cycle-{n}.json','w').write(json.dumps(out,indent=2))
