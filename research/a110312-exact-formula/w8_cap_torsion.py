from collections import Counter
from math import gcd
from square_flags import run as sq
from octagon_flags import run as octa

def cap(n,side,pairs):
 m=len(side); r=[((side[j] + (n//2)*f - (2*f-1)*side[i])%n,2*f-1)for i,j,f in pairs]
 anchors=[d for d,a in r if a<0];g=n
 for d,a in r:g=gcd(g,d if a>0 else d-anchors[0])
 e=n//g
 if e%2 or not anchors:return bool(anchors),e,-1
 # A mod2 character theta of D_e (primitive rotation ->1, chosen reflection->0)
 ch=[(d//g if a>0 else (d-anchors[0])//g)%2 for d,a in r]
 adj=[[]for _ in side]; ae=[]; k=0;sign=[]
 for j,(a,b,f)in enumerate(pairs):
  for u,v in [(a,(b+f)%m),((a+1)%m,(b+1-f)%m)]:
   adj[u].append((v,k,1));adj[v].append((u,k,-1));ae.append(j);k+=1
 seen=set(); fac=[]; T=[0]*len(pairs)
 for u0 in range(m):
  if all(k in seen for v,k,s in adj[u0]):continue
  u=u0;val=0
  while True:
   avail=[x for x in adj[u]if x[1]not in seen]
   if not avail:break
   v,k,sg=avail[0];seen.add(k);T[ae[k]]+=sg;val^=ch[ae[k]];u=v
  assert u==u0
  fac.append(val)
 assert all(z%2==0 for z in T)
 if 1 in fac:return bool(anchors),e,-2
 return bool(anchors),e,sum((t//2)*v for t,v in zip(T,ch))%2

def count():
 d=Counter();a,b=sq()
 for (ty,_,_),vals in b.items():
  for rim,ps,rev,*other in vals:
   sid=[];k=0
   for x in rim:
    if x<4:k=x
    sid.append(k)
   a=cap(4,sid,[(i,j,f)for (i,j),f in zip(ps,rev)])
   d['S',ty,*a]+=1
 x,y=octa()
 for (ty,*_),vals in y.items():
  for rim,ps,vr in vals:
   sid=[];k=-1
   for x in rim:
    if x=='T':k+=1
    sid.append(k)
   a=cap(8,sid,ps);d['H',ty,*a]+=1
 return d
if __name__=='__main__':
 for v,n in sorted(count().items()):print(*v,n)
