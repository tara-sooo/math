#!/usr/bin/env python3
"""Generate mod-p raw polygon vertex/moment data for two-residue folded-line tests."""
from two_residual_moments import *
from collections import Counter
def main(p,oa,ob,K):
 G,H=geom(p,oa,ob)
 print(p,K)
 for X in (G,H):
  W=Counter(v for piece in X for v in piece)
  I=integrals(p,X,K)
  print(len(W))
  for (x,y),k in W.items():print(x,y,int(k==1))
  for l in range(K+1):
   print(*[I[i,l-i] for i in range(l+1)])
if __name__=='__main__':main(*map(int,sys.argv[1:]))

