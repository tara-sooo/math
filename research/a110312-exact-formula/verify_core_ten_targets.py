"""Build all equal-norm endpoint pairs for the 203 relevant dyadic classes. R61 sources required."""
import sys,json,collections
from grid_ratio_filter import grouped,inv,ratio,variants
from grid_phase_pairs import rot
if __name__=='__main__':
 H,n,m=grouped()
 with open(sys.argv[2]) as f: wanted={tuple(z):i for i,(z,nu,j) in enumerate(json.load(f)) if nu==1}
 pairs=[];ep=set()
 for nm,vals in H.items():
  vals=sorted(vals);iv=inv(nm)
  for i,v in enumerate(vals):
   for w in vals[:i]:
    z=ratio(v,w,iv);c=min(variants(z))
    if c in wanted: pairs.append((wanted[c],v,w,z));ep.update((v,w))
 ep=sorted(ep);index={v:i for i,v in enumerate(ep)}
 with open(sys.argv[3],'w') as f:
  for i,u in enumerate(ep):print(i,0,*u,file=f)
  # one canonical endpoint per row; C++ makes all 8 raw keys and remembers rotation
 with open(sys.argv[4],'w') as f:
  for i,v,w,z in sorted(pairs):print(i,index[v],index[w],*z,file=f)
 print('classes',len(set(i for i,_,_,_ in pairs)),'pairs',len(pairs),'endpoints',len(ep))
