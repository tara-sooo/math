from itertools import product,combinations
from functools import lru_cache
from collections import Counter
from verify_octagon_pairings import matrices
from verify_octagon_dyadic_phase import entries
from verify_octagon_disk import cases,evaluate,walk
from verify_octagon_rim import signs,select
from verify_octagon_two_flats import subgroup
N=8
def rol(k,j):
 j%=4;return (((k&15)<<j | (k&15)>>(4-j))&15) + (((((k>>4)<<j | (k>>4)>>(4-j))&15))<<4)
def mm(a,b):
 res=0
 for j in range(4):
  if b>>j&1:res^=rol(a,j)
  if b>>(4+j)&1:res^=(rol(a,j)&15)<<4
 return res
def cc(x):return (x&0x55)^((x&0x22)<<2)^((x&0x88)>>2)
one,s=1,16
Z=2
z=0xeb  # corrected below
z=(1|2|8) ^ ((2|4|8)<<4)
assert mm(z,z)==1 and cc(z)==z
def res(tp,r,q):return rol(mm([1,16,17][tp],z if q%2 else 1),r)
def bits(x):
 while x:
  b=x&-x;x^=b;yield b.bit_length()-1
def reduce_xor(xs):
 s=0
 for x in xs:s^=x
 return s
class Lin:
 def __init__(self):self.rows={}
 def add(self,v):
  while v>1:
   i=v.bit_length()-1
   if i not in self.rows:self.rows[i]=v;return True
   v^=self.rows[i]
  return v==0
 def solution(self):
  coeff=1
  for i in sorted(self.rows):
   if (coeff&self.rows[i]).bit_count()%2:coeff|=1<<i
  return coeff>>1

def Crows(ops):
 b0=next(b for d,b in ops if d<0); step=subgroup(ops)
 ch1=sum(int(d<0)<<j for j,(d,b) in enumerate(ops))
 ch2=sum((((b-(b0 if d<0 else 0))//step)%2)<<j for j,(d,b) in enumerate(ops))
 return (ch1,ch2,12)
def coords(lb):
 j,f,g=lb[:3];offset=17 if f else 0
 xs=[0]
 for j0 in range(7):xs.append(xs[-1]^rol(1,j0))
 sq=offset;mids=[]
 for t in range(4):
  xs.append(sq)
  if t in (0,j):
   bb=f if t==0 else g
   mids.append(sq^rol((17 if bb else 1),2*t))
  sq^=rol(16,2*t)
 return xs+mids
def nm(g,h,R,Q):
 r,q,d=g;x,y,e=h;return ((r+d*x)%R,(q+d*y)%Q,d*e)
@lru_cache(None)
def Tval(g,v):
 r,q,d=g;w=cc(v) if d<0 else v
 return rol(mm(z if q%2 else 1,w),r)
def tclosure(gens,R,Q):
 GG=[(0,0,1)]; ix={GG[0]:0};tree=[];edges=[]
 for j,g in enumerate(GG):
  for c,h in enumerate(gens):
   k=nm(g,h,R,Q)
   if k not in ix:ix[k]=len(GG);GG.append(k);tree.append((ix[k],j,c))
   else:edges.append((ix[k],j,c))
 return GG,tree,edges
def gauss(D,v):
 while v:
  i=v.bit_length()-1
  if i not in D:D[i]=v;return
  v^=D[i]
def gather(gens,vals,R,Q,tvalues):
 GG,tree,others=tclosure(gens,R,Q)
 vs=[0]*len(GG);edges=tree+others;e0=[[Tval(g,v) for v in vals] for g in GG]
 # Schreier vector of full affine translation & generator usage. 
 fixed=[[x^(1<<(8+s)) for s,x in enumerate(row)] for row in e0]
 out={}
 for t in tvalues:
  for j,g in enumerate(GG):fixed[j][-1]=Tval(g,t)^(1<<15)
  for k,j,c in tree:vs[k]=vs[j]^fixed[j][c]
  D={};Du={}
  for k,j,c in others:
   x=vs[k]^vs[j]^fixed[j][c]
   gauss(D,x);gauss(Du,x&255)
  rank=8-(len(D)-len(Du))
  out[t]=rank
 return out
def main():
 import sys
 R,Q=8,2
 D={l:(links,x,y) for l,links,disk,x,y,step in cases() if evaluate(l,links,disk)[0]!='impossible'}
 out=[]
 for idx,lb,kind,bb,hh,delt in entries():
  if idx not in (185,189,219,223):continue
  links,x,y=D[lb];X=select(x,y);Y=y if x==X else x;ops=matrices(lb);step=subgroup(ops);coords_=coords(lb);gens=[(b%R,0,d) for d,b in ops]
  vals=[coords_[links[2*j][1]]^Tval(g,coords_[links[2*j][0]]) for j,g in enumerate(gens)]
  assert vals[2]==0
  assert all(Tval(g,coords_[links[2*j+1][0]])^vals[j]==coords_[links[2*j+1][1]] for j,g in enumerate(gens))

  res=Counter()
  # fixed points of rim rotations propagated using the first crossing (affine identity).
  x0=coords_[min(X)];y0=coords_[min(Y)]
  for rr,qq,dd in product(range(8),(1,),(-1,1)):
   if step==2 and rr%2==0:continue
   B=(rr,qq,dd);t=y0^Tval(B,x0)
   rank,=gather(gens+[B],vals+[0],R,Q,[t]).values()
   res[rank]+=1
  out.append((idx,res))
  print(idx,step,len(X),len(Y),sorted(res.items()),flush=True)
 assert out==[(185,{4:8}),(189,{4:8}),(219,{4:8}),(223,{4:8})]
 print("four remaining step-2 labels: all 32 odd-phase branches need four generators")
if __name__=="__main__":
 if not __debug__:raise SystemExit("run without -O")
 main()
