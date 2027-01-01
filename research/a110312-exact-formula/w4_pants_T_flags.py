"""Recover forced square T by true endpoint circuits and exact 2-RHS solve."""
from fractions import Fraction as F
from collections import Counter
from w4_multiboundary_replay import solve
import sys
C=Counter();D=Counter()
for ln in sys.stdin:
 if not ln.startswith("LABEL"):continue
 head,data,_=ln.split("|");_,ws,nb=head.split()
 if nb!="3":continue
 E=[tuple(map(int,z.split(':')))for z in data.split()]
 n=len(E);sd=[v[0]for v in E];h=sd.index(8);nxt=[(i+1)%h if i<h else h+(i+1-h)%(n-h)for i in range(n)]
 pp=[(i,j,b) for i,(_,j,b)in enumerate(E)if i<j]
 A=tuple(tuple(int(k==sd[i])+int(k==sd[j])for i,j,b in pp)for k in range(12))
 lens=solve(A);previous={nxt[i]:i for i in range(n)}
 groups=[{i}for i in range(n)];links=[]
 def join(p,q):
  u=next(v for v in groups if p in v);v=next(v for v in groups if q in v)
  if u is not v:u|=v;groups.remove(v)
 for j,((i,k,b),z)in enumerate(zip(pp,lens)):
  for p,q in ((i,nxt[k]if b else k),(nxt[i],k if b else nxt[k])):
   join(p,q);links.append((p,q,z))
 tip=[sd[i]!=sd[previous[i]]for i in range(n)]
 good=[g for g in groups if sum((1+(i>=h))*tip[i]for i in g)==4 and sum(not tip[i]for i in g)==1]
 Ts=list(g for g in good if sum(i>=h and tip[i]for i in g)==2)
 assert len(good)==3 and len(Ts)==1 and all(i>=h for i in Ts[0])
 g=Ts[0];sh=[];arms=[]
 for p,q,z in links:
  if p not in g:continue
  assert q in g
  (sh if tip[p] and tip[q] else arms).append(z)
 assert len(sh)==1 and len(arms)==2
 C[int(ws),sh[0],tuple(sorted(arms))]+=1
 D[tuple(sorted(sum(i>=h and tip[i]for i in g)for g in good))]+=1
assert D=={(0,1,2):332}
assert C=={(3,(0,1),((-1,1),(F(1,2),0))):12,(4,(0,1),((-2,1),(1,0))):320}
print(D);print(C)
