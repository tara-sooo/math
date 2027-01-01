from w4_nocross_area import correction
from math import gcd
from collections import Counter
import sys

def cap(n,s,ps):
 m=len(s);gs=[((s[j]+(n//2)*b-(2*b-1)*s[i])%n,2*b-1)for i,j,b in ps];rr=[a for a,d in gs if d<0];g=n
 for a,d in gs:g=gcd(g,a if d>0 else a-rr[0]);
 e=n//g;ch=([((a if d>0 else a-rr[0])//g)%2 for a,d in gs]if rr and e%2==0 else [0]*len(gs));adj=[[]for i in s];counts=[0]*len(ps)
 for f,(i,j,b)in enumerate(ps):
  for t,(u,v)in enumerate(((i,(j+b)%m),((i+1)%m,(j+1-b)%m))):
   tag=2*f+t;adj[u].append((v,tag,1));adj[v].append((u,tag,-1))
 seen=set();fac=0
 for q in range(m):
  if all(t in seen for v,t,s in adj[q]):continue
  k=q;val=0;fac+=1
  while True:
   pair=next(((v,t,d)for v,t,d in adj[k]if t not in seen),None)
   if pair is None:break
   v,t,d=pair;seen.add(t);counts[t//2]+=d;val^=ch[t//2];k=v
  assert k==q and val==0
 assert all(t%2==0 for t in counts)
 return bool(rr),e,sum((m//2)*z for m,z in zip(counts,ch))%2,len(ps)-fac+1

def run(rows):
 C=Counter();D=Counter();V=Counter();B=Counter()
 for line in rows:
  if not line.startswith('N '):continue
  v=line.split();he,d=map(int,v[1:3]);s,m,b=zip(*(tuple(map(int,q.split(':')))for q in v[3:]));Z=[]
  assert d==1
  for start,end,n,k in [(0,he,8,0),(he,16,4,8)]:
   sd=tuple(z-k for z in s[start:end]);pp=tuple((i-start,m[i]-start,b[i])for i in range(start,end)if i<m[i]);Z.append((*cap(n,sd,pp), not any(correction(sd,tuple((i,j)for i,j,z in pp),n))))
  (rh,eh,bh,gh,zh),(rs,es,bs,gs,zs)=Z; assert es==1 and gh+gs==6
  area=(not(rh and rs)) and (zs if rh else zh if rs else (zh or zs));parity=(rh and rs and (gh%2 or gs%2)) or (rh and eh%2==0 and (gh<4 or bh))
  trans=((not rh and not rs and eh<=2)) # previous DIRECTION bounds when S visible C1: G pure rotations in C1/C2
  axis=(not rh and eh==1 and rs);C[rh,rs,area,bool(parity),trans,axis]+=1;D[rh,rs,area or bool(parity) or trans or axis]+=1;V[area,bool(parity),trans,axis]+=1;B[rh,rs,gh,eh,bh,area,bool(parity)]+=1
 print('cells',sorted(C.items()));print('union',sorted(D.items())); print('sources',sorted(V.items()));print('totals',sum(C.values()),sum(v for(k,z,t,a),v in V.items()if k or z or t or a));print('parity',sum(v for(k,z,t,a),v in V.items()if z))
if __name__=='__main__':run(open(sys.argv[1]))
