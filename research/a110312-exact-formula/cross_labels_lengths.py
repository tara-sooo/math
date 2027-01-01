"""Replay full rank, exact atom lengths, visible rotation order and ordered area."""
from collections import Counter
from math import gcd
from pathlib import Path
import sympy as s
L=s.Symbol("L")
def main(path):
 counts=Counter(); alph=set(); coeff=Counter();ordc=Counter(); ranks=Counter()
 for row in open(path):
  if not row.startswith('ok'):continue
  _,k,h,t,_,*p=row.split()
  rec=[tuple(map(int,v.split(':'))) for v in p]
  cap=[0]*len(h)+[1]*len(t);side=[];j=-1
  for v in h+t:
   j+=v=='T';side.append(j)
  M=s.zeros(12,10)
  for j,(e,f) in enumerate(rec):M[side[e],j]+=1;M[side[f],j]+=1
  x,par=M.gauss_jordan_solve(s.Matrix([1]*8+[L]*4))
  ranks[M.rank()]+=1; assert len(par)==0
  counts[h,t]+=1;alph.update(x)
  vector={j:(v.subs(L,0),v.coeff(L)) for pair,v in zip(rec,x) for j in pair}
  ch=cs=0
  for j in range(12):
   sub=[vector[e] for e in range(20) if side[e]==j]
   c=sum((v[0]*w[1]-v[1]*w[0] for i,v in enumerate(sub) for w in sub[i+1:]),s.Integer(0))/2
   if j<8:ch+=c
   else:cs+=c
  assert ch==0
  q=8; cr=[];ex=[]
  theta=[b if b<8 else 2*(b-8) for b in side];sig=(-1)**int(k)
  for e,f in rec:
   if cap[e]==cap[f]:ex.append((theta[f]-theta[e])+4)
   else:cr.append(sig*theta[f]-theta[e])
  assert cr
  for j in ex+[v-cr[0] for v in cr]:q=gcd(q,j)
  coeff[8//q,abs(cs)]+=1;ordc[8//q]+=1
 print('rims:',sorted(counts.items()),'ranks:',ranks,'lengths:',sorted(map(str,alph)))
 print('visible rotation order:',ordc,'(order,absolute area correction):',coeff)
if __name__=='__main__':
 import sys
 main(sys.argv[1] if len(sys.argv)>1 else str(Path(__file__).with_name('cross_labels_all.txt')))
