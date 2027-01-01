#!/usr/bin/env python3
"""Linear-group test on the complete one-pentagon exterior list, no finite-ring search."""
from one_pentagon_rims import spans,search
import math
DIR=[(4,0),(4,1),(3,1),(2,1),(6,0),(0,0),(2,0),(1,1),(2,1),(6,0),(4,0),(4,1),(5,1),(6,1),(7,1),(0,1)]
def mul(g,h):
 k,e,d=g;j,f,v=h;return((k+d*j)%8,e+d*f,d*v)
def inv(g):k,e,d=g;return((-d*k)%8,-d*e,d)
def inspect(data):
 cuts,sw,T,cs,L,d0=data;assert not d0;rows,row,*_=spans(cuts);G=[];identity=(0,0,1)
 for i,j,s in T:
  k,e=DIR[row[i]];l,f=DIR[row[j]];a,b=int(row[i]>=7),int(row[j]>=7);d=(1 if a!=b else -1)*(-1)**s
  G.append((a,b,((l+4*s-d*k)%8,f-d*e,d)))
 phi=next(g for a,b,g in G if a==0 and b==1)
 U=[mul(inv(phi) if b else identity,mul(g,phi if a else identity)) for a,b,g in G]
 refl=next((g for g in U if g[2]==-1),None);R=sorted(set(g if g[2]==1 else mul(g,refl) for g in U))
 assert any(k in (2,6) and not e for k,e,_ in R)
 hasfree=any(e!=0 for k,e,d in R)
 if refl is not None and hasfree:return 'excluded noncyclic rotations within reflecting group',R,refl
 if refl is not None:
  assert all(k%2==0 for k,e,d in R)
  return 'finite D4',R,refl
 # Check the torsion part has order exactly four: find a mod-2 relation
 # k=e mod 2 for all rotations and find a free projection generator ±1.
 assert all((k-e)%2==0 for k,e,d in R) and any(abs(e)==1 for k,e,d in R)
 return 'preserving C4 x Z',R,refl
if __name__=='__main__':
 all_=[]
 for w in (0,2,4):
  stages,counts,keys,examples=search(w,all_.append)
  print('w',w,'length candidates',dict(stages),'disks',dict(counts),'cut patterns',len(keys))
 assert len(all_)==12
 for i,data in enumerate(all_):
  status,rot,refl=inspect(data);print(i+1,status,'rotations',rot,'reflection',refl)
