from square_flags import pairings,lengthpoly
import itertools as it
from collections import Counter,defaultdict
import sympy as sp

def canon(w):
 out=[]
 for rev in (0,1):
  v=w if not rev else w[::-1]
  for i,x in enumerate(v):
   if x!='T': continue
   vv=v[i:]+v[:i];out.append(tuple(vv))
 return min(out)
def rims():
 out=set()
 for part in it.combinations_with_replacement(range(8),4):
  if len(set(part)) not in (2,4):continue
  for an in it.combinations(range(4),2):
   groups=[[] for _ in range(8)]
   for j,i in enumerate(part):groups[i].append('A' if j in an else 'F')
   w=tuple(v for vs in groups for v in ('T',*vs)); c=canon(w)
   if c not in out:out.add(c);yield c
def solves(A):
 M=sp.Matrix(A);rhs=sp.Matrix([1]*len(A));rank=M.rank()
 if M.row_join(rhs).rank()>rank:return ()
 vs=set();n=len(A[0])
 for cols in it.combinations(range(n),rank):
  s=M[:,list(cols)]
  if s.rank()<rank or s.row_join(rhs).rank()>rank:continue
  xs=list(s.gauss_jordan_solve(rhs)[0])
  if min(xs)<0:continue
  v=[0]*n
  for j,x in zip(cols,xs):v[j]=x
  vs.add(tuple(v))
 if vs and all(any(v[i]>0 for v in vs) for i in range(n)):return tuple(sorted(vs))
 return ()
cache={}
def run():
 by=defaultdict(list);counts=Counter()
 for w in rims():
  n=len(w);side=[];s=-1
  for x in w:
   if x=='T':s+=1
   side.append(s)
  tips=[i for i,x in enumerate(w) if x=='T'];A,B=[i for i,x in enumerate(w) if x=='A']; F,G=[i for i,x in enumerate(w) if x=='F']
  if B-A==1 or (A-B)%n==1:continue   # adjacent flats
  full={i for i in range(n) if w[i]==w[(i+1)%n]=='T'}
  want={side[j] for j in set(range(n))-full}
  for ty,f0 in [('sing', ((A-1,A,1),(B-1,B,1))),('double',((A-1,B-1,0),(A,B,0))),('double',((A-1,B,1),(A,B-1,1)))]:
   forced=tuple(((a%n),(b%n),c) for a,b,c in f0)
   used={j for a,b,f in forced for j in [a,b]}
   assert not used&full and len(used)==4
   rest=tuple(set(range(n))-full-used)
   for pp in pairings(rest):
    pp0=tuple((a,b) for a,b,_ in forced)+pp
    m=tuple(tuple(sum(side[j]==k for j in p) for p in pp0) for k in sorted(want))
    if m not in cache:cache[m]=solves(m)
    vs=cache[m]
    if not vs:continue
    for bits in it.product(range(2),repeat=len(pp)):
     ps=forced+tuple((a,b,f) for (a,b),f in zip(pp,bits))
     for u in pairings(tuple(full)):
      for bs in it.product(range(2),repeat=len(u)):
       allp=ps+tuple((a,b,f) for (a,b),f in zip(u,bs))
       links=[[] for _ in w]
       for a,b,f in allp:
        for k,l in ((a,(b+f)%n),((a+1)%n,(b+1-f)%n)):
         links[k].append(l);links[l].append(k)
       good=True
       for j in (F,G):
        hit={j};todo=[j]
        while todo:
         for q in links[todo.pop()]:
          if q not in hit:hit.add(q);todo.append(q)
        if len(hit)!=5 or sum(k in tips for k in hit)!=4:good=False;break
       if not good:continue
       # orientation preserving same cap returns have rev=1; classify rotation subgroup and axes
       rc=tuple(((side[b]+4*f - (2*f-1)*side[a])%8,2*f-1) for a,b,f in allp)
       from math import gcd
       g=8
       revs=[d for d,eps in rc if eps==-1]
       for d,eps in rc:g=gcd(g,d if eps==1 else d-revs[0])
       typ=(ty,'P' if not revs else 'R',8//g,len(vs),len(rest)+4)
       counts[typ]+=1
       by[typ].append((w,allp,vs))
 return counts,by
if __name__=='__main__':
 c,b=run();print('rims=',len(list(rims())),'canonical label count',sum(c.values()))
 for t in sorted(c):print(t,c[t],b[t][0])
