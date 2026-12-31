"""Exact 7201/013 direct maximal H->J->B->C patch and B-corridor audit.
Only checks a partial transport and necessary permission for a corridor.
A connected admissible domain is not a simultaneous area assignment.
See audit_7201_corridor.py for the regular-hexagon subpatch.
"""
from audit_7201_corridor import R,H,A,rings,shared
from itertools import combinations
from collections import deque
def interval(p,a):
 return min(x[a] for x in p),max(x[a] for x in p)
def maybe_curve(p,q):
 for n in (0,1):
  a,b=interval(p,n);c,d=interval(q,n)
  if b<c or d<a:return False
 return True
def diff(z,a,b):
 return A.sn(z-a),A.sn(z-b)
def contains(p,x):
 w=0
 for a,b in A.edges(p):
  u,v=diff(x[1],a[1],b[1]);f=A.orient(a,b,x)
  if u>=0 and v<0 and f>0:w+=1
  if v>=0 and u<0 and f<0:w-=1
 return w!=0
def main():
 s,t,g,iv=R.setup('7201','0130000000')
 bh=H.inter(H.poly(s['B']),H.poly(R.poly(iv['C'],t['H'])))
 cos=[]
 for i in 'BCFIJ':
  m=R.prod(iv[i],g['B'])
  x=H.inter(bh,H.poly(R.poly(R.inverse(m),s['H'])))
  if x:cos.append((i,m,x))
 assert len(cos)==1 and cos[0][0]=='J'
 _,m,W=cos[0];Z=H.poly(R.poly(m,W));Wt=H.poly(R.poly(g['C'],W))
 X={k:([H.poly(s[k])] if k not in 'BH' else H.remove([H.poly(s[k])], W if k=='B' else Z)) for k in 'ABCDEFGHIJ'}
 X['J'].append(Z);X['C'].append(W)
 Y={k:([H.poly(R.poly(g[k],a)) for a in X[k]] if k!='H' else H.remove([H.poly(t['H'])],Wt)) for k in X}
 A.covers(A.regular(H.pent,5),[a for xs in X.values() for a in xs])
 A.covers(A.regular(H.D,12),[a for xs in Y.values() for a in xs])
 q=R.twice(Z)/R.twice(s['H']); assert 63749*R.ONE<100000*q<63750*R.ONE
 rX={k:rings(xs) for k,xs in X.items()};rY={k:rings(xs) for k,xs in Y.items()}
 for r in (rX,rY):
  assert all(len(r[k])=={'B':2,'H':3}.get(k,1) and all(len(z)==1 and H.twice(z[0])>0 for z in r[k]) for k in r)
 print('maximal starts J only; H used',float(q),'B two disks; C,F,I,J each one disk; H three disks in both parents',flush=True)
 # Each node lies in one convex source cell and in the inverse image of one
 # convex target cell. These interiors partition the open B-admissible set.
 # Nodes connect only along a positive-length subsegment.
 lab='BCFHIJ'
 U=[(k,j,p) for k in lab for j,p in enumerate(X[k])]
 V=[(k,j,H.poly(R.poly(iv['B'],p))) for k in lab for j,p in enumerate(Y[k])]
 N=[]
 for us,j,p in U:
  for vs,k,y in V:
   if not maybe_curve(p,y):continue
   c=H.inter(p,y)
   if c:N.append((us,vs,j,k,c))
 E=[set() for _ in N]
 for i,(*_,x) in enumerate(N):
  for j,(*_,y) in enumerate(N[:i]):
   if not maybe_curve(x,y):continue
   if any(shared(a,b,c,d) for a,b in A.edges(x) for c,d in A.edges(y)):E[i].add(j);E[j].add(i)
 seeds=[set(),set()]
 for i,(a,b,j,k,xy) in enumerate(N):
  if a!='B' or b!='B':continue
  center=tuple(sum((z[k] for z in xy),H.ZERO)/len(xy) for k in (0,1))
  h=[j for j,r in enumerate(rX['B']) if contains(r[0],center)];assert len(h)==1
  seeds[h[0]].add(i)
 assert all(seeds)
 def path(release,src_h,dst_h):
  Aset=set(release)|{'B'};src=Aset|({'H'} if src_h else set());dst=Aset|({'H'} if dst_h else set())
  valid={i for i,(a,b,*_) in enumerate(N) if a in src and b in dst}
  Q=deque((i,[i]) for i in seeds[0]);seen=set(seeds[0])
  while Q:
   i,pp=Q.popleft()
   if i in seeds[1]:return [N[j][0]+N[j][1] for j in pp]
   for j in sorted((E[i]&valid)-seen):seen.add(j);Q.append((j,pp+[j]))
  return None
 for sh,th in [(False,False),(True,False),(False,True),(True,True)]:
  ok=[]
  for n in range(5):
   for cc in combinations('CFIJ',n):
    if any(set(ss)<=set(cc) for ss,_ in ok):continue
    p=path(cc,sh,th)
    if p:ok.append((''.join(cc),p))
  print('allow H on source,target',int(sh),int(th),'minimum unlocked labels / one route',ok,flush=True)
if __name__=='__main__':main()
