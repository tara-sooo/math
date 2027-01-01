"""Exact necessary tests for a ten-letter four-owner W=2 core, when X is the single long link.
Usage: python3 verify_core_ten_geometry.py grid_phase_local.json targets.txt pairs.txt ends.bin
Requires the R61 modules grid_phase_pairs.py and grid_ratio_filter.py.
No floating point arithmetic or numerical trigonometry is used.
"""
import sys,json,collections,struct,math,functools
from itertools import permutations,product
from grid_phase_pairs import rot,neg,add,sub
from grid_ratio_filter import twist,invsign,mul2
def rots(w,f=rot):
 a=[w]
 for _ in range(7):a.append(f(a[-1]))
 return a
def conjv(v):return v[:4]+neg(v[4:])
S=10**7;F=10**40
R=math.isqrt(2*F*F);RR=math.isqrt(2*F**4);HH=math.isqrt((RR-F*F)//2);T=math.isqrt(RR-F*F)
assert (HH+1)**2*2>RR+1-F*F and (T+1)**2>RR+1-F*F
rad=(F,R,HH,T)
def quant(x,q):
 # Floor midpoint with by-construction distance <2 to the rounded coordinate.
 n=sum(a*b for a,b in zip(x,rad));err=sum(abs(a) for a in x[1:])
 t=n*S//(F*q);assert err*S < F*q
 return t
def point(v,q):return (quant(v[:4],q),quant(v[4:8],q))
def far(p,q,err=6):
 x=max(0,abs(p[0]-q[0])-err);y=max(0,abs(p[1]-q[1])-err)
 return (x*x+y*y)*F>(R+1)*S*S
def masksets(targets,bb):
 ep=[tuple(map(int,l.split()[2:])) for l in open(targets)]
 by={};sig=open(bb,'rb');N=struct.unpack('<I',sig.read(4))[0];assert N==len(ep)
 for idx,v in enumerate(ep):
  n=struct.unpack('<I',sig.read(4))[0];a=set();b=set();ab=set()
  for (s,) in struct.iter_unpack('<I',sig.read(4*n)):
   i=s&31;j=(s>>5)&31
   if i%3==2:a.add(i//3)
   if j%3==2:b.add(j//3)
   if i%3==2 and j%3==2:ab.add((i//3,j//3))
  by[v]=(a,b,ab)
 assert sig.read()==b'';sig.close();return ep,by
def phaseVec(local,pairs,ep,nu=1):
 phases=[tuple(z) for z,n,_ in local];P=[rots(z,twist) for z in phases]
 ans=[{} for z in phases]
 for line in open(pairs):
  i,a,b,*s=map(int,line.split())
  if nu is not None and local[i][1]!=nu:continue
  s=tuple(s)
  if s in P[i]:v,w,k=ep[a],ep[b],P[i].index(s)
  else:v,w,k=ep[b],ep[a],P[i].index(invsign(s))
  rr=ans[i].setdefault(v,(w,k));assert rr==(w,k)
 return ans
def lists(s,t,k):
 # v endpoint canonical in grid0; w=rot^k wcan endpoint in grid1.
 a,b,ab=s;A,B,AB=t
 yield from ((0,i,0,j) for i,j in ab)
 yield from ((1,(i+k)%8,1,(j+k)%8) for i,j in AB)
 yield from ((0,i,1,(j+k)%8) for i in a for j in B)
 yield from ((1,(i+k)%8,0,j) for i in A for j in b)
def candidates(z,vec,by,include_near=False):
 out=collections.defaultdict(set)
 one=(1,0,0,0,0,0,0,0,1)
 D=[[point(v,v[-1]) for v in rots(a,twist)] for a in (one,z)]
 for v,(w,k) in vec.items():
  x,y=point(v,2);rotv=rots(v)
  for l,i,m,j in lists(by[v],by[w],k):
   a=D[l][i];b=D[m][j];B=(x+b[0],y+b[1])
   if far((0,0),B) or far((x,y),a) or far(B,a,8):continue
   # Also require both long segments not to cross properly. Allow contact.
   # A narrow positive numerical threshold is used only for a definite crossing.
   def cr(p,q,r):return (q[0]-p[0])*(r[1]-p[1])-(q[1]-p[1])*(r[0]-p[0])
   def sg(t):return 1 if t>200*S else -1 if t< -200*S else 0
   if sg(cr((0,0),a,(x,y)))*sg(cr((0,0),a,B))<0 and sg(cr((x,y),B,(0,0)))*sg(cr((x,y),B,a))<0:continue
   # Union of both endpoints' long rods must fit the universal H long direction span.
   A=a;B=b
   if abs(A[0]*B[0]+A[1]*B[1])*2+20*S < S*S:continue
   for t,u in enumerate(rotv):out[(l,(i+t)%8,m,(j+t)%8)].add(u)
 return out

def records():
 pp=sorted(set(permutations((0,0,1,2,3))));words=[]
 for fwd in pp:
  for inv in pp:
   w=sum(([a,b] for a,b in zip(fwd,inv)),[])
   if any(w[i-1]==w[i] for i in range(10)):continue
   if not w.index(1)<w.index(2)<w.index(3):continue
   words.append(w)
 def rec(w):
  UF=list(range(10))
  def rt(t):
   t=t%10
   while t!=UF[t]:t=UF[t]
   return t
  def eq(t,u):UF[rt(t)]=rt(u)
  src={};dst={}
  for i,P in enumerate(w):
   if P==0:eq(i,i+1);continue
   a=i+(i%2);b=i+(1-i%2)
   if P in src:eq(src[P],a);eq(dst[P],b)
   src[P]=a;dst[P]=b
  labels=sorted(set(map(rt,range(10))))
  for bits in product((0,1),repeat=len(labels)):
   c0=dict(zip(labels,bits));s=tuple(c0[rt(i)] for i in range(10))
   if {s[i] for i in (0,2,4,6,8) if w[i]==0}!={0,1} or {s[i] for i in (1,3,5,7,9) if w[i]==0}!={0,1}:continue
   for j in (-2,-1,0):
    ep=2*(j+s[0])+1
    if abs(ep)!=1:continue
    for ds in product((1,-1),repeat=3):
     d=(1,)+ds;e=ep;q=[];cs=[0]*4
     for i,P in enumerate(w):
      q.append(j+s[i]+(1-e)//2);e*=d[P]
      a=(i+(i%2))%10;b=(i+1-i%2)%10
      cs[P]=(2*j+2*s[b]+1-d[P]*(2*j+2*s[a]+1))//2
     assert e==ep and cs[0]==0
     for rs in product(range(8),repeat=3):
      r=(0,)+rs
      par=[(d[P]<0)+2*(r[P]%2)+4*(cs[P]%2) for P in (1,2,3)]
      if 0 in par or len(set(par))!=3 or par[0]^par[1]^par[2]==0:continue
      a=0;u=[]
      for i,P in enumerate(w):
       u.append(a);a=(d[P]*(a-r[P]) if i%2 else d[P]*a+r[P])%8
      if a not in (2,6):continue
      if any(q[i]==0 and u[i]%2==0 for i in range(2,10,2)):continue
      SS=range(2,10,2);HH=range(1,10,2)
      if any(q[i]==q[k] and (u[i]-u[k])%4==2 for k in SS for i in SS if i<k):continue
      if any(q[i]==q[k] and (u[i]-u[k])%4==2 for k in HH for i in HH if i<k):continue
      pat=tuple(sorted(set((q[i]-q[1],(u[i]-u[1])%4) for i in HH)))
      yield tuple(w),pat,s,j,d,tuple(cs),r,q,u
 print('words',len(words),flush=True)
 for w in words:yield from rec(w)

def makeparams(rec):
 w,pat,s,j,d,cs,r,q,u=rec
 p=u[-1];P=w[-1];final=(d[P]*(p-r[P]))%8
 U=list(u)+[final];Q=list(q)+[0];states=s+(s[0],)
 g=[]
 for P in (1,2,3):
  ix=[t+(t%2) for t,p in enumerate(w) if p==P];a,b=ix
  lev=j+states[a];assert states[b]==states[a]
  g.append((Q[a]-lev,U[a],Q[b]-lev,U[b]));assert g[-1][0] in(0,1)and g[-1][2] in(0,1)
 return tuple(g),pat

def prep(w):
 cp=list(range(10))
 def rt(i):
  t=i%10
  while cp[t]!=t:t=cp[t]
  return t
 for t,P in enumerate(w):
  if P==0:cp[rt(t)]=rt(t+1)
 ad=collections.defaultdict(list)
 for P in [1,2,3]:
  ind=[i for i,p in enumerate(w) if p==P]
  for side in (0,1):
   v,h=[rt(i+((i%2)^side)) for i in ind]
   assert v!=h
   ad[v].append((h,P,side,1));ad[h].append((v,P,side,-1))
 cyc=[];vis=set()
 for x in sorted(ad):
  if x in vis:continue
  c=[];v=x;prev=None
  while v not in vis:
   vis.add(v);assert len(ad[v])==2
   h,P,side,d=next(a for a in ad[v] if not prev or tuple(a[1:3])!=prev)
   c.append((v,h,P,side,d));v=h;prev=(P,side)
  assert v==x;cyc.append(c)
 tag=[tuple((P,side) for _,_,P,side,_ in c) for c in cyc]
 co={P:[] for P in (1,2,3)}
 for c in cyc:
  xx=collections.defaultdict(lambda:[0,0])
  for _,_,P,side,d in c:xx[P][side]=d
  for P in (1,2,3):co[P].append(tuple(xx[P]))
 return tuple(rt(t) for t in range(10)),cyc,co
def mZ(z,v):
 a,b=v[:4],v[4:];c,d=z[:4],z[4:8]
 return sub(mul2(a,c),mul2(b,d))+add(mul2(a,d),mul2(b,c))
def all_pairs(z,vec):
 ws={}
 for v,(w,k)in vec.items():
  w=rots(w)[k]
  for v1,v2 in zip(rots(v),rots(w)):
   if v1 in ws:assert ws[v1]==v2
   ws[v1]=v2
 return ws

OBJ=(1,0,0,0,0,0,0,0,1);ZERO=(0,)*8
@functools.lru_cache(None)
def power(z,j):
 if j==0:return OBJ
 if j<0:return invsign(power(z,-j))
 if j==1:return z
 if j==2:
  k=mZ(z,z[:8]);return tuple(k)+(2*z[-1]**2,)
 raise Exception(j)
@functools.lru_cache(None)
def evalpos(z,v,j):
 if j==0:return point(v,4*z[-1])
 p=power(z,j);return point(mZ(p,v),8*z[-1]*p[-1])
@functools.lru_cache(None)
def unit(z,q,r):
 p=rots(power(z,q),twist)[r];return point(p,p[-1])

@functools.lru_cache(None)
def span(z,pat):
 v=[unit(z,q,r) for q,r in pat]
 # H's genuine common interval is narrower than 60 degrees (R21).
 # Thus |dot|>1/2 for each pair. With coordinate errors <2, the
 # following strict rejection has much more slack than the exact roundoff.
 return all(2*abs(a[0]*b[0]+a[1]*b[1])+20*S>=S*S for i,a in enumerate(v) for b in v[:i])
def reject(z,rec,roots,cy,nu):
 w,pat,states,j,ds,cs,rs,qs,us=rec;last=(ds[w[-1]]*(us[-1]-rs[w[-1]]))%8
 U=list(us)+[last];Q=list(qs)+[0];cc=[];positions={};Class={}
 for ic,c in enumerate(cy):
  x=ZERO
  for v,h,P,side,d in c:
   assert v not in positions;positions[v]=x;Class[v]=ic;x=add(x,nu[P-1][side+1]) if d>0 else sub(x,nu[P-1][side+1])
  assert x==ZERO
 offset=positions[roots[0]];C0=Class[roots[0]]
 fix=[roots[t] for t,P in enumerate(w) if P==0]
 for i1,a in enumerate(fix):
  for b in fix[:i1]:
   if Class[a]==Class[b] and positions[a]==positions[b]:return 'equal_R',None
 SS=collections.defaultdict(list);HH=collections.defaultdict(list); coords=[]
 for i,(q,r) in enumerate(zip(Q,U)):
  v=roots[i%10];c=Class[v];xx=positions[v] if c!=C0 else sub(positions[v],offset)
  p=evalpos(z,xx,j);D=unit(z,q,r);b=tuple(p[k]+D[k] for k in (0,1))
  coords.append((c,p,b))
  if i%2==0:
   if c==C0:
    for a in [p,b]:
     if a[0]<-5 or a[0]>S+5 or (a[1] if last==2 else -a[1])<-5 or (a[1] if last==2 else -a[1])>S+5:return 'outside_S',None
   SS[c]+=[p,b]
  else:HH[c]+=[p,b]
 for ast in SS.values():
  if any(max(a[k] for a in ast)-min(a[k] for a in ast)>S+10 for k in (0,1)):return 'square_width',None
 for ast in HH.values():
  if any(far(p,q,12) for i,p in enumerate(ast) for q in ast[:i]):return 'octdiam',None
 def sg(u):return 1 if u>300*S else -1 if u< -300*S else 0
 def cross(a,b,c):return (b[0]-a[0])*(c[1]-a[1])-(b[1]-a[1])*(c[0]-a[0])
 for i,(ci,a,b) in enumerate(coords):
  for cj,c,d in coords[i%2:i:2]:
   if ci!=cj:continue
   if sg(cross(a,b,c))*sg(cross(a,b,d))<0 and sg(cross(c,d,a))*sg(cross(c,d,b))<0:return 'cross',None
 return 'pass',coords

def close(local,ep,by,V):
 allRec=list(records()); ns=collections.Counter();tups=collections.Counter()
 for i,vec in enumerate(V):
  if not vec:continue
  z=tuple(local[i][0]);ws=all_pairs(z,V[i]);ss=candidates(z,V[i],by)
  if not ss:continue
  @functools.lru_cache(None)
  def transform(v,layer):return mZ(z,v) if layer else tuple(2*z[-1]*a for a in v)
  @functools.lru_cache(None)
  def op(v,sg,r):
   u=v if sg>0 else conjv(ws[v]);return rots(u)[r]
  @functools.lru_cache(None)
  def pool(ky,sS,sH,dp,rp,co):
   out=[]
   for v in ss[ky]:
    vs=transform(v,sS);vh=transform(op(v,dp,rp),sH)
    d=tuple(a*c+b*t for a,b in co for c,t in zip(vs,vh))
    out.append((d,v,vs,vh))
   return out
  for rec in allRec:
   w,pat,s,j,ds,cs,rs,qs,us=rec
   key,_=makeparams(rec)
   if not all(k in ss for k in key) or not span(z,pat):continue
   roots,cy,co=prep(w)
   pp=[]
   for P,ky in enumerate(key,1):
    o=w.index(P);sS=s[(o+o%2)%10];sH=s[(o+1-o%2)%10]
    pp.append(pool(ky,sS,sH,ds[P],rs[P],tuple(co[P])))
   order=sorted(range(3),key=lambda n:len(pp[n]));aa,bb,cc=(pp[n] for n in order)
   table=collections.defaultdict(list)
   for D,v,vs,vh in cc:table[D].append((v,vs,vh))
   nc=0
   for l,L,va,Va in aa:
    for r,R,vb,Vb in bb:
     T=tuple(-a-b for a,b in zip(l,r))
     for last in table.get(T,()):
      nu=sorted(zip(order,[(L,va,Va),(R,vb,Vb),last]));nu=[a[1] for a in nu]
      nc+=1
      yield i,rec,roots,cy,nu
   if nc:ns[i]+=1;tups[i]+=nc
  print('phase',i,'closure records',ns[i],'triples',tups[i],flush=True)

if __name__=='__main__':
 local=json.load(open(sys.argv[1]));assert sum(n==1 for z,n,k in local)==203
 ep,by=masksets(sys.argv[2],sys.argv[4]);V=phaseVec(local,sys.argv[3],ep)
 counts=collections.Counter();ph=collections.Counter()
 for i,rec,roots,cy,nu in close(local,ep,by,V):
  k,p=reject(tuple(local[i][0]),rec,roots,cy,nu);counts[k]+=1;ph[i,len(cy)]+=1
 print('Closed phase and number of cycle components:',sorted(ph.items()))
 print('Position rejections:',dict(sorted(counts.items())))
 assert sum(counts.values())>0 and counts['pass']==0
