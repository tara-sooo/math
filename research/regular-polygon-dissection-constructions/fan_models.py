from itertools import combinations_with_replacement, permutations, product
from collections import Counter
from fractions import Fraction
import numpy as np
from scipy.optimize import linprog

def patterns(n,k=4):
    out=[]
    for slots in combinations_with_replacement(range(2*n),k):
        if any(slots.count(i)>1 for i in slots if i%2==0): continue
        if slots!=min(tuple(sorted((i*s+2*t)%(2*n) for i in slots)) for s in [-1,1] for t in range(n)):continue
        out.append(slots)
    return out

def model(n,slots):
    B=[];ends=[];tip_ids=[];pieces=[];sides=[]
    for j in range(n):
        tip_ids.append(len(B));B.append((j,0))
        if 2*j in slots:ends.append(len(B)-1)
        for k in range(slots.count(2*j+1)):ends.append(len(B));B.append((j,k+1))
    N=len(B)
    for i in range(4):
        u,v=ends[i],ends[(i+1)%4];arc=[j%N for j in range(u,v+(N if v<u else 0)+1)]
        pieces.append((tuple([N]+arc),tuple([N+i]+arc[:-1]+[N+(i+1)%4])))
    angles=[(180*(n-2)//n if x[1]==0 else 180) for x in B]+[360]
    for j in range(n):sides.append(tuple(i for i,x in enumerate(B) if x[0]==j))
    return dict(n=n,slots=slots,B=B,N=N,ends=ends,pieces=pieces,angles=angles,sides=sides,tip_ids=tip_ids)

def opts(A,B):
    if len(A[0])!=len(B[0]):return []
    k=len(A[0]);return [tuple((j+d*i)%k for i in range(k)) for d in [1,-1] for j in range(k)]

def map_edges(emap,perm):
    k=len(emap);return [emap[perm[i] if (perm[(i+1)%k]-perm[i])%k==1 else perm[(i+1)%k]] for i in range(k)]

class UF:
    def __init__(self,n):self.p=list(range(n))
    def find(self,i):
        while self.p[i]!=i:self.p[i]=self.p[self.p[i]];i=self.p[i]
        return i
    def union(self,a,b):a,b=self.find(a),self.find(b);self.p[a]=b

def angle_bal(A,B,p,ps):
    a,b=len(A['angles']),len(B['angles']);u=UF(a+b)
    for i,j in enumerate(p):
        for v,w in zip(A['pieces'][i][0],[B['pieces'][j][0][k] for k in ps[i]]):u.union(v,a+w)
    sums=Counter()
    for i,x in enumerate(A['angles']):sums[u.find(i)]+=x
    for i,x in enumerate(B['angles']):sums[u.find(a+i)]-=x
    return all(x==0 for x in sums.values())

def length_matrix(A,B,p,ps):
    a,b=A['N']+4,B['N']+4;u=UF(a+b)
    for i,j in enumerate(p):
        for v,w in zip(A['pieces'][i][1],map_edges(B['pieces'][j][1],ps[i])):u.union(v,a+w)
    classes=sorted(set(u.find(i) for i in range(a+b)));ind={j:i for i,j in enumerate(classes)}
    rows=[]
    for shift,C in [(0,A),(a,B)]:
        for side in C['sides']:
            row=[0]*len(classes)
            for v in side:row[ind[u.find(v+shift)]]+=1
            rows.append(row)
    return rows,tuple(ind[u.find(i)] for i in range(a+b))

def rank_compatible(mat,n):
    a=[list(map(Fraction,row))+[Fraction(i<n),Fraction(i>=n)] for i,row in enumerate(mat)]
    k=len(mat[0]);r=0
    for j in range(k):
        s=next((s for s in range(r,len(a)) if a[s][j]),None)
        if s is None:continue
        a[s],a[r]=a[r],a[s];p=a[r][j];a[r]=[x/p for x in a[r]]
        for i in range(r+1,len(a)):
            if a[i][j]:q=a[i][j];a[i]=[x-q*y for x,y in zip(a[i],a[r])]
        r+=1
        if r==len(a):break
    return all(not any(row[-2:]) for row in a[r:])

def go(n,m):
    A=[model(n,p) for p in patterns(n) if n!=3 or all(2*i+1 in p for i in range(3))];B=[model(m,p) for p in patterns(m)];tot=Counter();survivors=[]
    for a in A:
        for b in B:
            ta=[len(p[0]) for p in a['pieces']];tb=[len(p[0]) for p in b['pieces']]
            if sorted(ta)!=sorted(tb):continue
            if n==4:
                if any(set([a['tip_ids'][i],a['tip_ids'][(i+2)%n]])<=set(v) for v,e in a['pieces'] for i in range(n)):continue
            tot['topologies']+=1
            for p in permutations(range(4)):
                if any(ta[i]!=tb[j] for i,j in enumerate(p)):continue
                oo=[]
                for i,j in enumerate(p):
                    v,w=a['pieces'][i][0],b['pieces'][j][0];n1=len(v)
                    oo.append([q for q in opts(a['pieces'][i],b['pieces'][j]) if all(not (v[k] in a['tip_ids'] and v[k] not in a['ends'] and w[q[k]] in b['tip_ids'] and w[q[k]] not in b['ends']) for k in range(n1))])
                for ps in product(*oo):
                    tot['matches']+=1
                    if not angle_bal(a,b,p,ps):continue
                    tot['angle_balance']+=1
                    mat,classes=length_matrix(a,b,p,ps)
                    if not rank_compatible(mat,n):continue
                    tot['length_rank']+=1
                    survivors.append((a,b,p,ps,mat,classes))
    print(n,m,tot,'survivors',len(survivors),flush=True)
    return survivors
if __name__=='__main__':
 import sys
 for n in map(int,sys.argv[1:] or ['3','4']):
  ss=go(n,6);np.save('fan'+str(n)+'.npy',np.array(ss,dtype=object),allow_pickle=True)
