"""Replay local residue-ring obstructions. Standard Python, no search for the central lifts.
Band orientation follows the fixed exterior labeling; counts apply only to the stated local model.
"""
from itertools import product,combinations
from functools import lru_cache
from collections import Counter
from verify_octagon_pairings import matrices
from verify_octagon_dyadic_phase import entries
from verify_octagon_two_flats import subgroup

N=8
def rol(k,j):
 j%=4;return (((k&15)<<j|(k&15)>>(4-j))&15)|((((k>>4)<<j|(k>>4)>>(4-j))&15)<<4)
def kc(a):return (a&5)|((a&2)<<2)|((a&8)>>2)
def km(a,b):
 r=0
 for i in range(4):
  if b>>i&1:r^=rol(a,i)
 return r
def mm(x,y):
 a,b=x&15,x>>4;c,d=y&15,y>>4;bd=km(b,d)
 return km(a,c)^km(bd,v0)^((km(a,d)^km(b,c)^km(bd,v1))<<4)
def cc(x):
 a,b=kc(x&15),kc(x>>4)
 return a^km(b,c0)^(km(b,c1)<<4)
def setmodel(t):
 # (w^2 constant, w^2 linear, cw constant/linear, z, s)
 global v0,v1,c0,c1,z,ss,zp
 v0,v1,c0,c1,z,ss=t;zp=[1]
 while True:
  v=mm(zp[-1],z)
  if v==1:break
  assert v not in zp;zp.append(v)
 assert cc(z)==zp[-1] and cc(ss)==ss
 assert all(cc(cc(x))==x for x in range(256))
 assert mm(ss,ss)==0
 return len(zp)
def res(tp,r,q):return rol(mm((1,ss,ss^1)[tp],zp[q%len(zp)]),r)

from verify_octagon_disk import cases,evaluate,walk
from verify_octagon_rim import select
def outer(label):
 j,f0,f1,br,sr,k1,cr=label[:7]
 H=[None]*8;H[0]=(2,0,0,+1);H[k1]=(3,k1,0,1-2*cr)
 for band,pair in enumerate(label[7:],4):
  a,b,rv=map(int,pair.split('-'));H[a]=(band,a,0,+1);H[b]=(band,b,0,1-2*rv)
 S=[];tfull=0
 for t in range(4):
  if t in (0,j):
   a=f0 if t==0 else f1
   e=(0,2*t,0,1 if t==0 else 1-2*br);c=(2 if t==0 else 3,2*t,0,+1)
   S+=([c,e] if not a else [e,c])
  else:
   S.append((1,2*t,0,1 if tfull==0 else 1-2*sr));tfull+=1
 return H,S
def coords(lb):
 j,f,g=lb[:3];offset=ss^1 if f else 0;xs=[0]
 for j0 in range(7):xs.append(xs[-1]^rol(1,j0))
 sq=offset;mids=[]
 for t in range(4):
  xs.append(sq)
  if t in (0,j):
   bb=f if t==0 else g
   mids.append(sq^rol((ss^1 if bb else 1),2*t))
  sq^=rol(ss,2*t)
 return xs+mids
def nm(g,h,R,Q):
 r,q,d=g;x,y,e=h;return ((r+d*x)%R,(q+d*y)%Q,d*e)
@lru_cache(None)
def Tval(g,v):
 r,q,d=g;w=cc(v) if d<0 else v
 return rol(mm(zp[q%len(zp)],w),r)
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


CERTS=[
    (11,4,1,0,4,2,0x828345000,0x0,0x6666,0x6666,0x0,0xf0,0x0),
    (11,4,2,0,8,4,0xd2c1c4080,0xf000f000f000f0,0x9966aaaa9966aaaa,0x555a6696555a6696,0xa0,0xc0,0xa0),
    (11,14,1,0,4,2,0x828345000,0x0,0x6666,0x6666,0x0,0xf0,0x0),
    (11,14,2,0,8,4,0x5802c080,0xf000f000f000f0,0xcc99cc66cc99cc66,0xcc69cc96cc69cc96,0x50,0xf0,0x0),
    (1,10,1,0,4,2,0x808104000,0x0,0xaaaa,0xaaaa,0x0,0x0,0x0),
    (1,10,2,0,8,4,0x80,0x0,0x0,0x0,0x0,0x0,0x0),
    (1,10,2,1,8,4,0x252028204,0xd278d278d278d278,0x55555555aaaaaaaa,0x872d872d78d278d2,0xc0,0x80,0xe0),
    (11,1,2,0,8,4,0x52c0c4080,0xf000f000f000f0,0xffaacc66ffaacc66,0xff96cc5aff96cc5a,0xa0,0x30,0xa0),
    (11,11,2,0,8,4,0x5802c080,0xf000f000f000f0,0xcc99cc66cc99cc66,0xcca5cc5acca5cc5a,0x50,0xf0,0x0),
    (1,0,1,0,4,2,0x202000000,0x0,0x0,0x0,0x0,0x0,0x0),
    (1,0,2,0,8,4,0x2000000,0x0,0x0,0x0,0x0,0x0,0x0),
    (1,0,2,1,8,4,0x202000000,0x0,0x0,0x0,0x0,0x0,0x0),
    (1,5,1,0,4,2,0x808104000,0x0,0xaaaa,0x6666,0x0,0x0,0x0),
    (1,5,2,0,8,4,0x80,0x0,0x0,0x0,0x0,0x0,0x0),
    (1,5,2,1,8,4,0x282211000,0xcccc0000cccc0000,0xff000000ff000000,0x2288dd882288dd88,0xa0,0xc6,0xa0),
    (1,15,1,0,4,2,0x808104000,0x0,0xaaaa,0x6666,0x0,0x0,0x0),
    (1,15,2,0,8,4,0x80,0x0,0x0,0x0,0x0,0x0,0x0),
    (1,15,2,1,8,4,0x2f2078000,0x0,0x55555555aaaaaaaa,0x441188ddbbee7722,0xc0,0x80,0xe0),
    (11,1,1,0,8,4,0x808104088,0xf0f0f0f0f0f0f0f0,0xaa5555aaaa5555aa,0x9669699696696996,0x50,0x0,0xa0),
    (11,11,1,0,8,4,0x808104088,0xf0f0f0f0f0f0f0f0,0xaa5555aaaa5555aa,0x9669699696696996,0x50,0x0,0xa0),
]

class Cert:
 def __init__(self,row):
  self.u,self.l,self.step,self.ur,self.R,self.Q,self.F,st0,st1,st2,*self.gf=row
  self.st=(st0,st1,st2)
 def f(self,v,w):
  return sum((v>>i&1)*(w>>j&1)*(self.F>>(i*(i+1)//2+j)&1) for i in range(8) for j in range(i+1))%2
 def edge(self,t,r,q,sign):
  return res(t,r,q),self.st[t]>>((r%self.R*self.Q+q%self.Q)*2+int(sign<0))&1
 def test_lifts(self):
  R,Q=self.R,self.Q
  for h,(b,k,d) in enumerate(((self.step,0,1),(self.ur,1,1),(0,0,-1))):
   mu=res(0,b,k);g=lambda v:mm(mu,cc(v) if d<0 else v)
   e=[[self.f(g(1<<i),g(1<<j))^self.f(1<<i,1<<j) for j in range(8)] for i in range(8)]
   assert all(e[i][i]==0 and all(e[i][j]==e[j][i] for j in range(8)) for i in range(8))
   def co(v):return ((v&self.gf[h]).bit_count()+sum(e[i][j]*(v>>i&1)*(v>>j&1) for i in range(8) for j in range(i+1,8)))%2
   for t,r,q,o in product(range(3),range(R),range(Q),(-1,1)):
    v,a=self.edge(t,r,q,o)
    assert self.edge(t,r+4,q,-o)==(v,a^self.f(v,v))
    assert self.edge(t,b+d*r,k+d*q,o)==(g(v),a^co(v))
 def word(self,es):
  v=a=0
  for b,r,q,o in es:
   t=2 if b==0 else 1 if b==1 else 0
   w,x=self.edge(t,r,q,o);a^=x^self.f(v,w);v^=w
  assert v==0
  return a
def check():
 D={lb:(links,x,y) for lb,links,disk,x,y,step in cases() if evaluate(lb,links,disk)[0]!='impossible'}
 X=[(i,l,subgroup(matrices(l))) for i,l,kind,b,h,d in entries() if not d];assert len(X)==104
 summaries={}
 for u,l in sorted({r[:2] for r in CERTS}):
  setmodel((0,0,0,1,u|(km(u,l)<<4),16));Tval.cache_clear()
  cs=[Cert(r) for r in CERTS if r[:2]==(u,l)]
  for c in cs:c.test_lifts()
  exclusions=[];even=[]
  for idx,lb,step in X:
   H,S=outer(lb);bad=[]
   for ur in ([0,1] if step==2 else [0]):
    rejected=any(c.word(H)!=c.word(S) for c in cs if (c.step,c.ur)==(step,ur))
    if not rejected and ((u,l)==(1,10) or ((u,l) in ((11,4),(11,14)) and step==2)):
     links,x,y=D[lb];XX=select(x,y);Y=y if x==XX else x;cc0=coords(lb);ops=matrices(lb)
     gg=[(b,0,d) for d,b in ops]
     ts=[cc0[links[2*j][1]]^Tval(g,cc0[links[2*j][0]]) for j,g in enumerate(gg)]
     assert ts[2]==0 and all(cc0[links[2*j+1][1]]==(Tval(g,cc0[links[2*j+1][0]])^ts[j]) for j,g in enumerate(gg))
     x0,y0=cc0[min(XX)],cc0[min(Y)];rejected=True
     for r,d in product(range(8),(-1,1)):
      if step==2 and r%2!=ur:continue
      B=(r,1,d);v=y0^Tval(B,x0)
      rank,=gather(gg+[B],ts+[0],8,2,[v]).values()
      if rank<=3:rejected=False;break
    bad.append(rejected)
   if all(bad):exclusions.append(idx)
  A={i for i,lb,step in X if lb[0]==1}
  assert len(A)==68 and A<=set(exclusions)
  four={185,189,219,223};extras={177,181,183,186,188,192,194,196,211,215,217,220,222,226,228,230}
  if (u,l) in ((11,4),(11,14)):assert set(exclusions)==A|four
  if (u,l)==(1,10):assert set(exclusions)==A|four|extras
  summaries[u,l]=len(exclusions)
  print('normalized base / s-ratio',u,l,'excluded among 104',len(exclusions))
 print("v(b)=1: all remaining IDs:",[i for i,lb,st in X if lb[0]==2 and i not in four|extras])
if __name__=='__main__':
 if not __debug__:raise SystemExit("use Python without -O")
 check()
