from cycle_search import *

def sign_rhs(q,r,n):
 if q==0:return (r>0)-(r<0)
 if q<0:return -sign_rhs(-q,-r,n)
 if r>=0:return 1
 z=-Fraction(r,q)
 v=Fraction(6)-z*z if n==3 else Fraction(27,4)-z**4
 return (v>0)-(v<0)

def rays(n):
 ys=np.array(list(product((-1,0,1),repeat=n+6)),dtype=np.int64);sg=np.array([sign_rhs(int(q),int(r),n) for q,r in zip(ys[:,:n].sum(axis=1),ys[:,n:].sum(axis=1))]);return ys[sg<=0],sg[sg<=0]

def run(n,ka,kb):
 Y,sg=rays(n);As=list(gen(n,ka));Bs=list(gen(6,kb));idx=defaultdict(list)
 for b in Bs:idx[tuple(sorted(len(v) for v,e in b['pieces']))].append(b)
 cnt=Counter();cache={};used=set()
 for A in As:
  for B in idx[tuple(sorted(len(v) for v,e in A['pieces']))]:
   opts={(i,j):local(A,B,i,j) for i in range(4) for j in range(4)}
   for p in permutations(range(4)):
    oo=[opts[i,j] for i,j in enumerate(p)]
    if not all(oo):continue
    for ps in product(*oo):
     cnt['local']+=1
     if angle(A,B,p,ps)!=2:continue
     cnt['angle']+=1;M=lengthmat(A,B,p,ps)
     if not rank(M,n):continue
     cnt['rank']+=1;key=tuple(tuple(row) for row in M)
     if key not in cache:
      C=Y@np.array(M,dtype=np.int64);ok=np.all(C>=0,axis=1)&((sg<0)|np.any(C>0,axis=1));ii=np.flatnonzero(ok)
      cache[key]=tuple(map(int,Y[ii[0]])) if len(ii) else None
     y=cache[key]
     assert y is not None,('no ternary certificate',n,ka,kb,M)
     # Independent scalar rational verification.
     z=[sum(y[i]*row[j] for i,row in enumerate(M)) for j in range(len(M[0]))];s=sign_rhs(sum(y[:n]),sum(y[n:]),n)
     assert min(z)>=0 and (s<0 or s==0 and max(z)>0)
     used.add(y);cnt['exact_exclusion']+=1
 assert cnt['rank']==cnt['exact_exclusion']
 res=dict(n=n,types=[ka,kb],counts=dict(cnt),unique_matrices=len(cache),used_rays=[list(y) for y in sorted(used)])
 print(n,ka,kb,dict(cnt),'matrices',len(cache),'rays',len(used),flush=True);return res
if __name__=='__main__':
 out=[run(3,'Y','F'),run(4,'Y','F'),run(4,'D','T')];open('cycle-exact-results.json','w').write(json.dumps(out,indent=2)+'\n')
