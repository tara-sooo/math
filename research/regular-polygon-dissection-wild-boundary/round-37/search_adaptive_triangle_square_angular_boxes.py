"""Discovery-only search for adaptive triangle-square angular boxes. Requires numpy/scipy.
Numerical results are not certificates until the independent standard-library verifier accepts every requested root. Set CFG for partial discovery only.
An optional unverified tube fallback emits T; current ranked-window verifier rejects T rather than trusting it. Do not treat partial or unsupported output as proof."""
import itertools,math,sys,json
from fractions import Fraction as F
import numpy as np
from scipy.optimize import linprog

D=18 # 6 translations, 3 source cuts, 3 square cuts, 2+2 common points, one auxiliary switch
EXACT=False
def num(n,d=1):return F(n,d) if EXACT else n/d
def vec():return np.array([num(0)]*(D+1),dtype=object if EXACT else float)
def one(c=0):a=vec();a[-1]=c;return a
def var(i):a=vec();a[i]=1;return a
def pconst(z):return np.stack([one(a) for a in z])
def xy(i):return np.stack((var(i),var(i+1)))
def U(a,s):z=num(a,1000);c=(1-z*z)/(1+z*z);d=2*z/(1+z*z);return np.array(((c,-s*d),(d,s*c)),dtype=object if EXACT else float)
def setup(T=(-700,-1061,-397),sg=(1,1,1),epsilon=5,exact=False):
 global EXACT,R,ETA,ROOTS,SQ,ANG,V,M,DOM,Q,TRI,X,SC
 EXACT=exact
 h=num(13160745,10**7);r=num(7598355,10**7);a=num(17320505,10**7)
 ROOTS=[(0,h),(-r,0),(r,0)];SQ=[(0,0),(1,0),(1,1),(0,1)];ANG=[U(t,s) for t,s in zip(T,sg)]
 V=list(map(pconst,ROOTS));M=list(map(pconst,SQ));ETA=num(epsilon,1000);SC=num(1,10**5)
 # rational reference S with guards within 3e-6 of the exact true guards at every legal argument
 TRI=[((0,1),0),((-a/2,num(-1,2)),h/2),((a/2,num(-1,2)),h/2)]
 Q=[((1,0),0),((-1,0),1),((0,1),0),((0,-1),1)];DOM=[TRI,Q];X=[V,M]
def f(i,x):return ANG[i]@(x-V[i])+xy(2*i)
def g(i,y):return ANG[i].T@(y-xy(2*i))+V[i]
def evalword(tag,word,x):
 for i in word:x=(g if tag else f)(i,x);tag=1-tag
 return x
def eps(d):return num(8,5)*ETA*d+SC*(d+1)
def guards(tag,x,err=0):return [n[0]*x[0]+n[1]*x[1]+one(c+err) for n,c in DOM[tag]]
def at(tag,k,t):
 a=X[tag][k];b=X[tag][(k+1)%len(X[tag])];return a+np.stack(((b[0,-1]-a[0,-1])*t,(b[1,-1]-a[1,-1])*t))
def allcfg():return [(o,v,k) for o in [(0,1,2),(0,2,1)] for v in range(4) for k in itertools.product(range(3),repeat=3) if sum(k)==4]
def basics(cfg):
 o,v,ct=cfg;pos=v;data={};sides=[[] for i in range(4)];rims=[]
 for i,k in zip(o,ct):data[i]=((pos+k)%4,[(pos+j+1)%4 for j in range(k)]);pos=(pos+k)%4
 out=[];z=one(0);d=one(1)
 for i in range(3):
  out+=guards(1,xy(2*i));p=var(6+i);before=var(6+(i-1)%3)
  for e,a,b in [(i,z,p),((i-1)%3,before,d)]:
   rims.append((0,e,(i,),a,b,True))
   for t in (a,b):out+=guards(1,evalword(0,[i],at(0,e,t)),eps(1))
  # Each source vertex has 1-sqrt2/(2*r)>1/16 of its source edge.
  out += [p-one(num(1,16)),one(num(15,16))-p]
  prev=o[o.index(i)-1];e,cc=data[i];e0=data[prev][0];cut1,cut2=var(9+prev),var(9+i)
  if not cc:
   out.append(cut2-cut1);sides[e].append((i,cut1,cut2,False))
  else:
   sides[e0].append((i,cut1,d,False));sides[e].append((i,z,cut2,False))
   for k,l in zip(cc,cc[1:]):sides[k].append((i,z,d,True))
  for y in [at(1,e0,cut1),at(1,e,cut2)]+[M[k] for k in cc]:out+=guards(0,g(i,y),eps(1))
  out+=guards(1,f(i,xy(12)),eps(1))+guards(0,g(i,xy(14)),eps(1))
 for e,seq in enumerate(sides):
  for i,a,b,nondeg in seq:rims.append((1,e,(i,),a,b,nondeg))
 for k in range(9,12):out+=[var(k),one(1)-var(k)]
 out+=guards(0,xy(12),SC)+guards(1,xy(14))
 return out,rims
def proj1(rows):
 t=D-1;P=[];N=[];Z=[]
 for r in rows:
  if r[t]>0:P.append(r)
  elif r[t]<0:N.append(r)
  else:Z.append(r)
 for a in P:
  for b in N:Z.append((-b[t])*a+a[t]*b)
 return Z
def tube(tag,e,word,a,b,nondeg):
 m=len(word);g0=tag^(m%2);i=word[-1];J=[k for k in range(3) if k!=i]
 def go(w,t):return evalword(tag,w,at(tag,e,t))
 def h(w,t):return guards(tag^(len(w)%2),go(w,t),eps(len(w)))
 alt=[];t=var(D-1)
 if not nondeg:alt.append([a-b,b-a])
 for j in J:alt.append(h(word+(j,),a)+h(word+(j,),b))
 for j,k in (J,J[::-1]):
  alt.append(h(word+(j,),a)+h(word+(k,),b)+proj1([t-a,b-t]+h(word+(j,),t)+h(word+(k,),t)))
 seg=go(word,one(1))-go(word,one())
 for n,c in DOM[g0]:
  dot=n[0]*seg[0,-1]+n[1]*seg[1,-1]
  if abs(dot)>num(17,10)*m*ETA+4*SC:continue
  # Liberal on a near-aligned visit: its whole carried block must lie on the supporting line.
  hh=lambda t:n[0]*go(word,t)[0]+n[1]*go(word,t)[1]+one(c)
  alt.append([s*hh(t0)+one(eps(m)) for s in (1,-1) for t0 in (a,b)])
 return alt
def clean(row):
 # All checked variables in magnitude <=2.  Integer rows retain an outward buffer:
 # rounding is done in the exact verifier, with no reliance on float discriminants.
 sc=10**7
 a=np.array([int(round(x*sc)) for x in row[:-1]],dtype=object if EXACT else float)
 er=2*sum(abs(row[j]*sc-a[j]) for j in range(D))
 c=math.ceil(row[-1]*sc+er)
 return tuple(map(int,a))+(c,)
def flat(rows):
 return list(dict.fromkeys(clean(x) for x in rows))
def nrm(r):return max(1,max(map(abs,r)))
def lp(rows):
 A=np.array([np.asarray(r,float)/nrm(r) for r in rows]);z=linprog(np.r_[np.zeros(D),-1.0],A_ub=np.c_[-A[:,:-1],np.ones(len(rows))],b_ub=A[:,-1],bounds=[(-2.,2.)]*D+[(None,None)],method='highs')
 if not z.success:raise ValueError(z.message)
 return z.x[-1],z.x[:-1],-z.ineqlin.marginals
def solve(T,sg,ep):
 setup(T,sg,ep); totals=[0]*4;openlist=[]
 for idx,cfg in enumerate(allcfg()):
  rows,rims=basics(cfg); rows=flat(rows); a,x,lam=lp(rows)
  if a< -1e-6:totals[0]+=1;continue
  # use only nondegenerate source arms and full target bars at first pass
  arms=[p for p in rims if p[-1]];alts=[[flat(z) for z in tube(*p)] for p in arms]
  vals=[]
  for k,aa in enumerate(alts):
   o=[lp(rows+zz)[0] for zz in aa];vals.append((sum(v>=-1e-6 for v in o),max(o),k))
  if min(vals)[0]==0:totals[1]+=1;continue
  def search(R,remaining,depth):
   v,x,lam=lp(R)
   if v< -1e-6:return 0,None
   if not remaining:return 1,x
   if depth>10:return 1,x
   bc=None
   for _,_,k in sorted(z for z in vals if z[2] in remaining):
    feasible=[(u,o) for u,zz in enumerate(alts[k]) if (o:=lp(R+zz)[0])>=-1e-6]
    if not feasible:return 0,None
    if bc is None or len(feasible)<len(bc[1]):bc=(k,feasible)
    if len(feasible)<=1:break
   k,fe=bc
   for u,v in fe:
    f,p=search(R+alts[k][u],remaining-{k},depth+1)
    if f:return f,p
   return 0,None
  ok,pt=search(rows,set(range(len(arms))),0)
  if ok:totals[3]+=1;openlist.append((idx,pt[:6].tolist(),min(vals)));print("open",idx,cfg,pt[:6].round(3),'cnt',len(arms),flush=True)
  else:totals[2]+=1
 print("total base/simple tube/full tubes/open",totals,flush=True)
 return openlist

def numview(sg,T,Y):
 r=(3.)**(-.25);h=1/r;V=np.array([[0,h],[-r,0],[r,0]])
 mat=np.array([[[float(x) for x in row] for row in U(a,s)] for a,s in zip(T,sg)])
 Y=np.array(Y).reshape(3,2)
 def act(tag,i,p):return ((p-Y[i])@mat[i]+V[i]) if tag else ((p-V[i])@mat[i].T+Y[i])
 def gg(tag,p):
  x,y=p.T;w=np.ones_like(x);return np.stack((x,1-x,y,1-y) if tag else (y,(h-y-np.sqrt(3)*x)/2,(h-y+np.sqrt(3)*x)/2),axis=-1)
 return act,gg
def choose(T,sg,Y,ep,number=10,N=47):
 act,gg=numview(sg,T,Y);out=[];ex=1e-5;rho=.001;en=ep*.001
 for g in (0,1):
  if g: xs=ys=(np.arange(N)+.5)/N
  else:xs=(np.arange(N)+.5)/N*1.52-.76;ys=(np.arange(N)+.5)/N*1.317
  xx,yy=np.meshgrid(xs,ys);points=np.stack((xx.flatten(),yy.flatten()),axis=1);zz=gg(g,points).min(axis=1)-rho-ex
  x=[act(g,i,points) for i in range(3)];src=[gg(1-g,p).min(axis=1)-rho-1.6*en-2*ex for p in x]
  ret=[[None if k==i else gg(g,act(1-g,k,x[i])) for k in range(3)] for i in range(3)]
  for i,j in itertools.combinations(range(3),2):
   d=x[j]-x[i];j0=np.argmax(np.abs(d),axis=1); sign=d[np.arange(len(points)),j0]>0
   margin=[zz,src[i],src[j],np.abs(d).max(axis=1)/2-rho-1.6*en-3*ex]
   keys=[j0,sign]; 
   for a in (i,j):
    for k in range(3):
     if a==k:continue
     xx=ret[a][k];margin.append(-xx.min(axis=1)-rho-3.2*en-4*ex);keys.append(xx.argmin(axis=1))
   margin=np.min(np.stack(margin,axis=0),axis=0);seen=set()
   for t in np.argsort(-margin):
    if margin[t]<=0 or len(seen)>=number:break
    par=(g,i,j,tuple(int(q[t]) for q in keys))
    if par in seen:continue
    seen.add(par);out.append((margin[t],par,points[t]))
 return sorted(out,key=lambda x:-x[0])[:number]
def arows(key):
 g0,i,j,iv=key;axis,positive=iv[:2];axis=int(axis);sg=1 if positive else -1;rho=num(1,1000);y=xy(16)
 ux=[evalword(g0,[l],y) for l in (i,j)];r=guards(g0,y,-rho-SC)
 for x in ux:r+=guards(1-g0,x,-rho-num(8,5)*ETA-2*SC)
 r+=[sg*(ux[1][axis]-ux[0][axis])/2-one(rho+num(8,5)*ETA+3*SC)]
 t=2
 for i0,x in zip((i,j),ux):
  for k in range(3):
   if k==i0:continue
   v=evalword(1-g0,[k],x); rr=guards(g0,v,0);r.append(-rr[iv[t]]-one(rho+num(16,5)*ETA+4*SC));t+=1
 return r

def select3(T,sg,Y,ep,number=7,N=45):
 act,gg=numview(sg,T,Y);e=1e-5;rho=.001;et=ep*.001;out=[]
 for tg in (0,1):
  if tg: xs=ys=(np.arange(N)+.5)/N
  else:xs=(np.arange(N)+.5)/N*1.52-.76;ys=(np.arange(N)+.5)/N*1.317
  X,Y0=np.meshgrid(xs,ys);P=np.stack((X.flatten(),Y0.flatten()),axis=1);en=gg(tg,P).min(1)-rho-e
  Z=[act(tg,i,P) for i in range(3)];zg=[gg(1-tg,z) for z in Z]
  rr={(i,l):act(1-tg,l,Z[i]) for i in range(3) for l in range(3) if i!=l}
  sr={(i,l):gg(tg,y).min(1)-rho-3.2*et-3*e for (i,l),y in rr.items()}
  bad={(i,l,m):gg(1-tg,act(tg,m,y))for (i,l),y in rr.items() for m in range(3) if m!=l}
  for i,j in itertools.combinations(range(3),2):
   k=3-i-j
   for l in range(3):
    if l==i:continue
    for b in range(3):
     if b==j:continue
     Q0=rr[(i,l)];Q1=rr[(j,b)]
     margins=[en,zg[i].min(1)-rho-1.6*et-2*e,zg[j].min(1)-rho-1.6*et-2*e,sr[(i,l)],sr[(j,b)],-zg[k].min(1)-rho-1.6*et-2*e];keys=[]
     for dd,mul in ((Q0-P,1.6),(Q1-P,1.6),(Q1-Q0,3.2)):
      ax=np.argmax(abs(dd),axis=1);pos=dd[np.arange(len(P)),ax]>0
      margins.append(np.abs(dd).max(1)/2-rho-mul*et-4*e);keys.extend((ax,pos))
     keys.append(zg[k].argmin(axis=1))
     for a,l0 in ((i,l),(j,b)):
      for m in range(3):
       if m==l0:continue
       ww=bad[a,l0,m];keys.append(ww.argmin(axis=1));margins.append(-ww.min(1)-rho-4.8*et-5*e)
     score=np.min(np.stack(margins,axis=0),axis=0);found=set()
     for idx in np.argsort(-score):
      if score[idx]<=0 or len(found)>=number:break
      key=(tg,i,j,l,b,tuple(int(v[idx]) for v in keys))
      if key in found:continue
      found.add(key);out.append((score[idx],key,P[idx]))
 return sorted(out,key=lambda z:-z[0])[:number]
def threerows(key):
 tg,i,j,l,b,iv=key;rho=num(1,1000);p=xy(16)
 src=[evalword(tg,[k],p) for k in (i,j)]
 others=[evalword(1-tg,[k],q) for k,q in zip((l,b),src)]
 W=guards(tg,p,-rho-SC)
 for q in src:W+=guards(1-tg,q,-rho-num(8,5)*ETA-2*SC)
 for q in others:W+=guards(tg,q,-rho-num(16,5)*ETA-3*SC)
 for n,(dd,t) in enumerate(((others[0]-p,num(8,5)),(others[1]-p,num(8,5)),(others[1]-others[0],num(16,5)))):
  ax,pos=iv[2*n:2*n+2];W.append((1 if pos else -1)*dd[ax]/2-one(rho+t*ETA+4*SC))
 k=3-i-j;W.append(-guards(1-tg,evalword(tg,[k],p),0)[iv[6]]-one(rho+num(8,5)*ETA+2*SC))
 h1=7
 for y,l0 in zip(others,(l,b)):
  for m in range(3):
   if m==l0:continue
   W.append(-guards(1-tg,evalword(tg,[m],y),0)[iv[h1]]-one(rho+num(24,5)*ETA+5*SC));h1+=1
 return W



class PieceClip:
 def __init__(self):
  self.container=[(-2.,-2.),(2.,-2.),(2.,2.),(-2.,2.)]
 @staticmethod
 def cut(P,row):
  if not P:return []
  x,y,c=row
  if abs(x)+abs(y)<1.e-13:return P if c>=1e-10 else []
  D0=[];a,b=P[-1];h0=x*a+y*b+c
  for s,t in P:
   h=x*s+y*t+c
   if (h0>0)!=(h>0):
    ar=h0/(h0-h);D0.append((a+ar*(s-a),b+ar*(t-b)))
   if h>=0:D0.append((s,t))
   a,b,h0=s,t,h
  return D0
 def find(self,positive,choices,limit=8):
  P=self.container
  for row in positive:
   P=self.cut(P,row)
   if len(P)<3:return []
  out=[]
  def f(P,j,keys):
   if j==len(choices):
    xx=np.array(P).mean(axis=0);z=np.r_[xx,1.];sc=min(np.dot(v,z)for v in positive+[choices[k][a] for k,a in enumerate(keys)])
    if sc>1e-8:out.append((sc,tuple(keys),xx));return
   else:
    for h,r in enumerate(choices[j]):
     v=self.cut(P,r)
     if len(v)>=3:f(v,j+1,keys+[h])
  f(P,0,[]);return sorted(out,key=lambda z:-z[0])[:limit]
def clipchoose(T,sg,Y,ep,Nbest=7):
 act,gg=numview(sg,T,Y);out=[];c=PieceClip();E=ep/1000.;rb=.001;ee=1e-5
 P=np.array([[1.,0.],[0.,1.],[0.,0.]])
 def lin(z,pad=0):
  a=np.array(z);return np.stack((a[0]-a[2],a[1]-a[2],a[2]-pad),axis=-1)
 def h(tag,z,pad):return list(lin(gg(tag,z),pad))
 def bad(tag,z,pad):return list(lin(-gg(tag,z),pad))
 def apart(z,pad):
  return [lin(v*z[:,k]/2,pad) for k in (0,1) for v in (-1,1)]
 for g in (0,1):
  base=h(g,P,rb+ee);Z=[act(g,i,P) for i in range(3)]
  zp=[h(1-g,x,rb+1.6*E+2*ee) for x in Z]; zm=[bad(1-g,x,rb+1.6*E+2*ee) for x in Z]
  cand=c.find(base,zm,Nbest)
  for sc,keys,x in cand:out.append((sc,(g,tuple(keys)),x))
  B={(i,k):act(1-g,k,Z[i]) for i in range(3) for k in range(3) if k!=i}
  for i,j in itertools.combinations(range(3),2):
   k=3-i-j; ex=[]
   for u in (i,j):
    for l in range(3):
     if u!=l:ex.append(bad(g,B[u,l],rb+3.2*E+4*ee))
   q=c.find(base+zp[i]+zp[j],ex+[apart(Z[j]-Z[i],rb+1.6*E+3*ee)],Nbest)
   for sc,keys,x in q:
    ax,si=divmod(keys[-1],2);out.append((sc,(g,i,j,(ax,si)+keys[:-1]),x))
   for t in range(3):
    if t==i:continue
    for l in range(3):
     if l==j:continue
     a,b=B[i,t],B[j,l];req=base+zp[i]+zp[j]+h(g,a,rb+3.2*E+3*ee)+h(g,b,rb+3.2*E+3*ee)
     ex=[zm[k]]
     for yp,kk in ((a,t),(b,l)):
      for m in range(3):
       if m!=kk:ex.append(bad(1-g,act(g,m,yp),rb+4.8*E+5*ee))
     ex+=[apart(a-P,rb+1.6*E+4*ee),apart(b-P,rb+1.6*E+4*ee),apart(b-a,rb+3.2*E+4*ee)]
     q=c.find(req,ex,Nbest)
     for sc,keys,x in q:
      sig=tuple(h0 for z1 in keys[-3:] for h0 in divmod(z1,2))+keys[:-3];out.append((sc,(g,i,j,t,l,sig),x))
 return sorted(out,key=lambda z:-z[0])[:Nbest]

def misscand(T,sg,Y,ep,N=49):
 act,gg=numview(sg,T,Y);ep=ep*.001;out=[]
 for tag in (0,1):
  if tag:x=y=(np.arange(N)+.5)/N
  else:x=(np.arange(N)+.5)/N*1.52-.76;y=(np.arange(N)+.5)/N*1.317
  xx,yy=np.meshgrid(x,y);p=np.stack((xx.flatten(),yy.flatten()),axis=1);m=[gg(tag,p).min(1)-.0011];keys=[]
  for i in range(3):g=gg(1-tag,act(tag,i,p));m.append(-g.min(1)-.0011-1.6*ep);keys.append(g.argmin(axis=1))
  sc=np.min(np.stack(m),axis=0);seen=set()
  for j in np.argsort(-sc):
   if sc[j]<=0 or len(seen)>=3:break
   k=(tag,tuple(int(a[j]) for a in keys))
   if k in seen:continue
   seen.add(k);out.append((sc[j],k,p[j]))
 return sorted(out,key=lambda z:-z[0])
def missrows(key):
 g,iv=key;p=xy(16);rho=num(1,1000);W=guards(g,p,-rho-SC)
 for i in range(3):
  q=evalword(g,[i],p);W.append(-guards(1-g,q,0)[iv[i]]-one(rho+num(8,5)*ETA+2*SC))
 return W

def ymorphism(key,localY=None,trio=None):
 R=threerows(key) if len(key)==6 else missrows(key) if len(key)==2 else arows(key);A=np.array([np.array([r[16],r[17]],float) for r in R])
 if trio is None:
  xv=np.zeros(D+1);xv[-1]=1;xv[:6]=localY
  rr=np.array([float(np.array(r,float)@xv) for r in R]);z=linprog([0,0,-1],A_ub=np.c_[-A,np.ones(len(A))],b_ub=rr,bounds=[(None,None)]*3,method='highs')
  if not z.success:return None,None
  if z.x[-1]<=0:return None,None
  tight=np.flatnonzero(z.ineqlin.residual<1e-8)
  cand=list(itertools.combinations(tight,3))
  if not cand:return None,None
  trio=list(max(cand,key=lambda q:abs(np.linalg.det(np.c_[A[list(q)],-np.ones(3)]))))
 i,j,k=trio;a=R[j]-R[i];b=R[k]-R[i];det=a[16]*b[17]-a[17]*b[16]
 if abs(det)<1e-9:return None,None
 u=(-a*b[17]+b*a[17])/det;v=(-b*a[16]+a*b[16])/det;u[16]=u[17]=v[16]=v[17]=0
 rows=[]
 for r in R:
  w=r+r[16]*u+r[17]*v;w[16]=w[17]=0;rows.append(w)
 return rows,list(map(int,trio))
def inner(row):return tuple(-x for x in clean(-row))
def track(T,sg,ep):
 setup(T,sg,ep);stats=[0]*5
 for idx,cfg in enumerate(allcfg()):
  rr,arms=basics(cfg);rows=flat(rr);b0,xx,l=lp(rows)
  if b0< -1e-6:stats[0]+=1;continue
  cand=choose(T,sg,xx[:6],ep,10,47)
  if not cand:print('NO center',idx,xx[:6].round(3),flush=True);stats[4]+=1;continue
  best=(999,None)
  for _,key,y in cand:
   W,tr=ymorphism(key,xx[:6]); 
   if W is None:continue
   W=list(dict.fromkeys(inner(w) for w in W))
   req=[lp(rows+[tuple(-a for a in row)])[0] for row in W]
   good=[q for q,s in enumerate(req) if s>=-1e-6]
   if len(good)<best[0]:best=(len(good),(key,tr,good))
  print('near',idx,'base',round(b0,4),'areas',[(round(v,3),k[0:3]) for v,k,y in cand[:2]],'not-uniform',best,flush=True)
  stats[1 if best[0]==0 else 2]+=1
 print('base/area/other/0/no',stats)



def hingeR(key):
 tag,i,e,num0,den,iv=key;tt=num(num0,den);p=at(tag,e,one(tt));q=evalword(tag,[i],p)
 W=[];jj=0
 for j in range(3):
  if i==j:continue
  ww=guards(1-tag,evalword(tag,[j],p),0);W.append(-ww[iv[jj]]-one(num(8,5)*ETA+3*SC+num(1,10000)));jj+=1
 for j in range(3):
  if i==j:continue
  ww=guards(tag,evalword(1-tag,[j],q),0);W.append(-ww[iv[jj]]-one(num(16,5)*ETA+4*SC+num(1,10000)));jj+=1
 # A true local side match transports the unit inward normals in the same direction.
 # The triangular side must be incident to the moving apex: opposite height > square width.
 poss=[]
 for eS in range(3):
  if i not in (eS,(eS+1)%3) or (tag==0 and eS!=e):continue
  n=np.array(TRI[(eS+2)%3][0],dtype=object if EXACT else float)
  ns=ANG[i]@n
  for eQ in range(4):
   if tag==1 and eQ!=e:continue
   h0=(2,1,3,0)[eQ];nq=Q[h0][0];sn=sum((ns[a]-nq[a])**2 for a in range(2))
   if sn<=(ETA+3*SC)**2:poss.append((h0,-guards(1,xy(2*i),0)[h0]))
 return W,poss
def hingefind(T,sg,x,ep):
 act,gg=numview(sg,T,x[:6]);x1=np.r_[x,1.];out=[]
 for t,P in enumerate(([np.array([float(a) for a in q]) for q in ROOTS], [np.array(q,float)for q in SQ])):
  for e,p in enumerate(P):
   pp=P[(e+1)%len(P)];z=np.stack([p+(pp-p)*k/32 for k in range(1,32)])
   site=[act(t,k,z) for k in range(3)];r1=[gg(1-t,a) for a in site]
   for i in range(3):
    hh=[r1[j] for j in range(3)if i!=j]+[gg(t,act(1-t,j,site[i])) for j in range(3)if i!=j]
    m=np.min(np.stack([-g.min(1)-(.0032 if j>=2 else .0016)*ep-.00015 for j,g in enumerate(hh)]),axis=0);seen=set()
    for k in np.argsort(-m):
     if m[k]<=0:break
     iv=tuple(int(g[k].argmin())for g in hh)
     if iv in seen:continue
     seen.add(iv);key=(t,i,e,int(k+1),32,iv);W,bars=hingeR(key)
     if min(np.dot(aa,x1) for aa in W)<=0:continue
     if bars and any(np.dot(bb,x1)>=-1.e-7 for h0,bb in bars):continue
     out.append((m[k],key,W,bars))
 return sorted(out,key=lambda w:-w[0])[:6]

def crossrules():
 arms=[]
 for i in range(3):
  for j in ((i+1)%3,(i-1)%3):
   k=3-i-j;e=i if j==(i+1)%3 else j;n=ANG[i]@np.array(TRI[k][0],dtype=object if EXACT else float);
   d=ANG[i]@np.array([ROOTS[j][s]-ROOTS[i][s] for s in range(2)],dtype=object if EXACT else float)
   arms.append((i,xy(2*i),f(i,at(0,e,var(6+e))),n,d))
 out=[]
 for ii,jj in itertools.combinations(range(6),2):
  i,a,b,n,d=arms[ii];j,c,e,w,s=arms[jj]
  if i==j:continue
  u=n@s;v=w@d;err=num(16,5)*ETA+6*SC
  if min(abs(u),abs(v))<=err:continue
  su=1 if u>0 else -1;sv=1 if v>0 else -1
  core=[-su*(n@(c-a)),su*(n@(e-a)),-sv*(w@(a-c)),sv*(w@(b-c))]
  core=[z-one(err+num(1,10000)) for z in core]
  if min(su,sv)<0:out.append((str(ii)+'/'+str(jj),core));continue
  for k,(src,other) in enumerate([(b,j),(e,i)]):
   for h,z in enumerate(guards(0,g(other,src),0)):
    out.append((str(ii)+'/'+str(jj)+'/'+str(k)+'/'+str(h),core+[-z-one(err+SC)]))
 return dict(out)

def certweights(rows,lam):
 co=[(i,int(round(q*1e10))) for i,q in enumerate(lam) if q>5e-11]
 vis=[sum(F(k*r[j],nrm(r)) for i,k in co for r in [rows[i]]) for j in range(D+1)]
 if vis[-1]+2*sum(abs(c) for c in vis[:-1])>=0:return None
 return [[int(i),k] for i,k in co]
def negrows(ww):return [tuple(-t for t in inner(w)) for w in ww]
def pick(rows,aa):
 worst=1.e-6;idx=[]
 for k,r in enumerate(aa):
  v,x,lambda0=lp(rows+[r]);worst=max(v,worst)
  if v>=-1e-6:idx.append(k)
 return (len(idx),worst),idx
def makeproof(T,sg,ep,outfile,maxdepth=18):
 setup(T,sg,ep);Xrules=crossrules();tree={};stat=[0]*7
 def rec(rows,rims,depth,used,idx):
  v,x,lam=lp(rows);stat[0]+=1
  if v< -1e-6:
   ww=certweights(rows,lam)
   if ww is not None:stat[1]+=1;return ['Z',ww]
  if depth>maxdepth or v<-1.e-6:return None
  xc=np.r_[x,1.];cand=[]
  for _,key,rr,bars in hingefind(T,sg,x,ep):
   if ('x',key) in used:continue
   ww=negrows(rr)+[clean(b) for h,b in bars];sc,idxs=pick(rows,ww);cand.append((sc,'E',key,ww,idxs))
   if len(idxs)<=1:break
  for name,rr in Xrules.items():
   if ('x',name) in used:continue
   if min(np.array(q,float)@xc for q in rr)>1.e-5:
    ww=negrows(rr);sc,idxs=pick(rows,ww);cand.append((sc,'X',name,ww,idxs))
  cs=clipchoose(T,sg,x[:6],ep,9); hs=[]
  for _,key,y in cs:
   rr,tr=ymorphism(key,x[:6]);
   if rr is None:continue
   marker=(key,tuple(tr))
   if ('a',marker) in used:continue
   ww=negrows(rr)
   if min(-np.dot(q,xc)/nrm(q) for q in ww)<=1.e-8:continue
   sc,idxs=pick(rows,ww);cand.append((sc,'H' if len(key)==6 else 'M' if len(key)==2 else 'A',marker,ww,idxs))
   if not idxs:break
  cand.sort(key=lambda c:c[0])
  if cand:
   sc,tag,key,ww,idxs=cand[0];stat[2 if tag in ('A','H','M') else 3]+=1
   used=used|{('a' if tag in ('A','H','M') else 'x',key)};branches=[];
   if depth<3:print(' d',depth,idx,tag,'continuations',len(idxs),'uniform',round(v,4),flush=True)
   before=[]
   # First failing sufficient row: all earlier outward-failure rows may safely
   # be constrained <=0, partitioning what was an overlapping disjunction.
   for q in ww:
    t=rec(rows+before+[q],rims,depth+1,used,idx)
    if tag!='E' or len(branches)<4:before.append(tuple(-v for v in q))
    if t is None:return None
    branches.append(t)
   return [tag+'O',key,branches]
  # A physical, nonpointwise frontier split if disk geometry meets no robust pattern.
  opts=[]
  for k,p in enumerate(rims):
   if ('t',k) in used or not p[-1]:continue
   al=[[clean(q) for q in rr] for rr in tube(*p)]
   if all(min((np.dot(r,xc)/nrm(r) for r in rr),default=1)<-1.e-6 for rr in al):
    vals=[lp(rows+rr)[0] for rr in al];opts.append((sum(v>=-1e-6 for v in vals),max(vals),k,al))
  if opts:
   _,_,k,al=min(opts,key=lambda o:o[:3]);stat[4]+=1;bk=[]
   for rr in al:
    t=rec(rows+rr,rims,depth+1,used|{('t',k)},idx)
    if t is None:return None
    bk.append(t)
   return ['T',k,bk]
  print('uncovered',idx,depth,'v',v,'Y',x[:6].round(4),flush=True);stat[5]+=1
  return None
 for idx,c in enumerate(allcfg()):
  if os.getenv('CFG') and idx not in set(map(int,os.getenv('CFG').split(','))):continue
  raw,rims=basics(c);rows=[clean(x) for x in raw]
  p=rec(rows,rims,0,set(),idx)
  tree[str(idx)]=p
  if p is not None:stat[6]+=1
  if idx in (14,16,18,19):print('done',idx,p is not None,stat,flush=True)
 with open(outfile,'w') as f:json.dump({'T':T,'s':sg,'ep':ep,'tree':tree},f,separators=(',',':'))
 print('summary nodes,leaves,area,cross,tube,open,configs',stat,flush=True)
 return stat

import os
if __name__=="__main__":
 args=sys.argv[1:];T=tuple(map(int,args[:3])) if args else (-700,-1061,-397);mask=int(args[3]) if len(args)>3 else 0;ep=int(args[4]) if len(args)>4 else 5
 makeproof(T,tuple(-1 if mask>>i&1 else 1 for i in range(3)),ep,args[5] if len(args)>5 else 'proofangle.json')
