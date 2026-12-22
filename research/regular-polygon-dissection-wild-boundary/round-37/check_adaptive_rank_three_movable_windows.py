"""Verify all-translation triangle/square angular boxes using only exact rational arithmetic.
usage: python check_adaptive_affine_disk_and_crossings.py witness.json
Discovery LP/margins are not trusted or needed. No third-party Python packages."""
import json,sys,itertools
from fractions import Fraction as F
from math import ceil
D=18
SCALE=10**7
SC=F(1,10**5)
def z(a=0):return (F(0),)*D+(F(a),)
def var(i):return tuple(F(j==i) for j in range(D+1))
def plus(x,y):return tuple(a+b for a,b in zip(x,y))
def minus(x,y):return tuple(a-b for a,b in zip(x,y))
def times(x,t):return tuple(a*t for a in x)
def neg(x):return tuple(-a for a in x)
def xy(i):return (var(i),var(i+1))
def add(x,y):return tuple(plus(a,b) for a,b in zip(x,y))
def sub(x,y):return tuple(minus(a,b) for a,b in zip(x,y))
def vpoint(x):return tuple(z(a) for a in x)
def dot(n,p):return plus(times(p[0],n[0]),times(p[1],n[1]))
def mat(A,p):return tuple(dot(n,p) for n in A)
def arr(A,p):return tuple(sum(n[k]*p[k] for k in (0,1)) for n in A)
def dot0(n,v):return sum(a*b for a,b in zip(n,v))
h=F(13160745,10**7);r=F(7598355,10**7);a=F(17320505,10**7)
for c,e,t in ((h,4,3),(r,4,F(1,3)),(a,2,3)):
 assert (c-F(5,10**7))**e<t<(c+F(5,10**7))**e
V0=[(0,h),(-r,0),(r,0)];Q0=[(0,0),(1,0),(1,1),(0,1)]
POLY=[V0,Q0]
HP=[[((0,1),0),((-a/2,F(-1,2)),h/2),((a/2,F(-1,2)),h/2)],
    [((1,0),0),((-1,0),1),((0,1),0),((0,-1),1)]]
def inside(tag,p,er):return [plus(dot(n,p),z(c+er)) for n,c in HP[tag]]
def makeU(t,s):
 b=F(t,1000);c=(1-b*b)/(1+b*b);d=2*b/(1+b*b);return ((c,-s*d),(d,s*c))
def f(i,p):return add(mat(U[i],sub(p,vpoint(V0[i]))),xy(2*i))
def g(i,p):return add(mat(tuple(zip(*U[i])),sub(p,xy(2*i))),vpoint(V0[i]))
def at(tag,e,v):
 P=POLY[tag];p=P[e];q=P[(e+1)%len(P)]
 return (plus(z(p[0]),times(v,q[0]-p[0])),plus(z(p[1]),times(v,q[1]-p[1])))
def eps(d):return F(8,5)*ETA*d+SC*(d+1)
def clean(row):
 a=[round(x*SCALE) for x in row[:-1]];err=2*sum(abs(x*SCALE-v) for x,v in zip(row,a))
 return tuple(a)+(ceil(row[-1]*SCALE+err),)
def cfgs():return [(o,p,ct) for o in ((0,1,2),(0,2,1)) for p in range(4)
 for ct in itertools.product(range(3),repeat=3) if sum(ct)==4]
def base(cfg):
 o,p,ct=cfg;d={}
 for i,n in zip(o,ct):d[i]=((p+n)%4,[(p+j+1)%4 for j in range(n)]);p=(p+n)%4
 R=[]
 for i in range(3):
  R+=inside(1,xy(2*i),0);q=var(6+i);w=var(6+(i-1)%3)
  for e,lo,hi in ((i,z(),q),((i-1)%3,w,z(1))):
   for t in (lo,hi):R+=inside(1,f(i,at(0,e,t)),eps(1))
  R+=[minus(q,z(F(1,16))),minus(z(F(15,16)),q)]
  prev=o[o.index(i)-1];e,cc=d[i];e0=d[prev][0];q1,q2=var(9+prev),var(9+i)
  for y in [at(1,e0,q1),at(1,e,q2)]+[vpoint(Q0[k]) for k in cc]:R+=inside(0,g(i,y),eps(1))
  R+=inside(1,f(i,xy(12)),eps(1))+inside(0,g(i,xy(14)),eps(1))
  # The numeric search added this ordering row before the target rows.
  if not cc:
   n=2*3+4+3;R.insert(len(R)-n,minus(q2,q1))
 for k in range(9,12):R.extend((var(k),minus(z(1),var(k))))
 R+=inside(0,xy(12),SC)+inside(1,xy(14),0)
 return [clean(row) for row in R]
def crossrules():
 arms=[]
 for i in range(3):
  for j in ((i+1)%3,(i-1)%3):
   k=3-i-j;e=i if j==(i+1)%3 else j
   n=arr(U[i],HP[0][k][0]);d=arr(U[i],tuple(x-y for x,y in zip(V0[j],V0[i])))
   arms.append((i,xy(2*i),f(i,at(0,e,var(6+e))),n,d))
 out={}
 for ii,jj in itertools.combinations(range(6),2):
  i,A,B,n,d=arms[ii];j,C,E,w,s=arms[jj]
  if i==j:continue
  u=dot0(n,s);v=dot0(w,d);err=F(16,5)*ETA+6*SC
  if min(abs(u),abs(v))<=err:continue
  su=1 if u>0 else -1;sv=1 if v>0 else -1
  vals=[times(dot(n,sub(C,A)),-su),times(dot(n,sub(E,A)),su),
        times(dot(w,sub(A,C)),-sv),times(dot(w,sub(B,C)),sv)]
  vals=[minus(x,z(err+F(1,10000))) for x in vals];key=f'{ii}/{jj}'
  if min(su,sv)<0:out[key]=vals;continue
  for t,(src,other) in enumerate(((B,j),(E,i))):
   for l,h0 in enumerate(inside(0,g(other,src),0)):
    out[key+f'/{t}/{l}']=vals+[minus(neg(h0),z(err+SC))]
 return out
def arearows(data):
 key,trio=data;tag,i,j,iv=key;axis,pos=iv[:2];assert tag in (0,1) and 0<=i<j<3 and axis in (0,1) and pos in (0,1)
 rho=F(1,1000);y=xy(16);q=[(g if tag else f)(k,y) for k in (i,j)]
 R=inside(tag,y,-rho-SC)
 for x in q:R+=inside(1-tag,x,-rho-F(8,5)*ETA-2*SC)
 R.append(minus(times(minus(q[1][axis],q[0][axis]),F(1 if pos else -1,2)),z(rho+F(8,5)*ETA+3*SC)))
 k0=2
 for l,x in zip((i,j),q):
  for k in range(3):
   if k==l:continue
   v=(f if tag else g)(k,x);p=inside(tag,v,0);h0=iv[k0];assert 0<=h0<len(p);k0+=1
   R.append(minus(neg(p[h0]),z(rho+F(16,5)*ETA+4*SC)))
 assert k0==len(iv);return morph(R,trio)

def miss(key):
 tag,iv=key;assert tag in (0,1) and len(iv)==3
 y=xy(16);rho=F(1,1000);W=inside(tag,y,-rho-SC)
 for i in range(3):
  vv=(g if tag else f)(i,y);ff=inside(1-tag,vv,0);h=iv[i];assert 0<=h<len(ff)
  W.append(minus(neg(ff[h]),z(rho+F(8,5)*ETA+2*SC)))
 return W
def star(key):
 tag,i,j,l,b,iv=key;assert tag in (0,1) and 0<=i<j<3 and l in (0,1,2) and b in (0,1,2) and i!=l and j!=b and len(iv)==11
 rho=F(1,1000);p=xy(16);go=(g if tag else f);back=(f if tag else g)
 u,v=go(i,p),go(j,p);yy,zz=back(l,u),back(b,v)
 W=inside(tag,p,-rho-SC)
 for q in (u,v):W+=inside(1-tag,q,-rho-F(8,5)*ETA-2*SC)
 for q in (yy,zz):W+=inside(tag,q,-rho-F(16,5)*ETA-3*SC)
 for n,(a,b0,factor) in enumerate(((yy,p,F(8,5)),(zz,p,F(8,5)),(zz,yy,F(16,5)))):
  ax,pos=iv[2*n:2*n+2];assert ax in (0,1) and pos in (0,1)
  W.append(minus(times(minus(a[ax],b0[ax]),F(1 if pos else -1,2)),z(rho+factor*ETA+4*SC)))
 k=3-i-j;row=inside(1-tag,go(k,p),0);assert 0<=iv[6]<len(row)
 W.append(minus(neg(row[iv[6]]),z(rho+F(8,5)*ETA+2*SC)))
 ctr=7
 for a,k in ((yy,l),(zz,b)):
  for m in range(3):
   if k==m:continue
   row=inside(1-tag,go(m,a),0);assert 0<=iv[ctr]<len(row)
   W.append(minus(neg(row[iv[ctr]]),z(rho+F(24,5)*ETA+5*SC)));ctr+=1
 return W
def rimhinges(key):
 tag,i,e,nt,dt,iv=key
 assert tag in (0,1)and i in (0,1,2) and 0<=e<len(POLY[tag]) and 0<nt<dt and len(iv)==4
 p=at(tag,e,z(F(nt,dt)));go=(g if tag else f);back=(f if tag else g);q=go(i,p);W=[]
 for j in range(3):
  if j==i:continue
  hs=inside(1-tag,go(j,p),0);h=iv[len(W)];assert 0<=h<len(hs)
  W.append(minus(neg(hs[h]),z(F(8,5)*ETA+3*SC+F(1,10000))))
 for j in range(3):
  if j==i:continue
  hs=inside(tag,back(j,q),0);h=iv[len(W)];assert 0<=h<len(hs)
  W.append(minus(neg(hs[h]),z(F(16,5)*ETA+4*SC+F(1,10000))))
 rows=[clean(neg(w)) for w in W]
 for es in range(3):
  if i not in (es,(es+1)%3)or(tag==0 and es!=e):continue
  n=arr(U[i],HP[0][(es+2)%3][0])
  for eq in range(4):
   if tag==1 and eq!=e:continue
   k=(2,1,3,0)[eq];nq=HP[1][k][0]
   if sum((a-b)**2 for a,b in zip(n,nq))<=(ETA+3*SC)**2:rows.append(clean(neg(inside(1,xy(2*i),0)[k])))
 return rows

def morph(R,trio):
 i1,j1,k1=trio;assert len(set(trio))==3 and all(0<=t<len(R) for t in trio)
 a=minus(R[j1],R[i1]);b=minus(R[k1],R[i1]);det=a[16]*b[17]-a[17]*b[16];assert det!=0
 u=times(plus(times(a,-b[17]),times(b,a[17])),1/det);v=times(plus(times(b,-a[16]),times(a,b[16])),1/det)
 def purge(x):return x[:16]+(F(0),F(0))+(x[-1],)
 u=purge(u);v=purge(v)
 return [purge(plus(w,plus(times(u,w[16]),times(v,w[17])))) for w in R]
def leaf(rows,data):
 val=[F(0)]*(D+1);seen=set()
 for i,k in data:
  assert isinstance(i,int) and isinstance(k,int) and 0<=i<len(rows) and k>0 and i not in seen;seen.add(i)
  w=rows[i];c=F(k,max(1,max(map(abs,w))))
  val=[a+c*b for a,b in zip(val,w)]
 assert val[-1]+2*sum(abs(t) for t in val[:-1])<0,'exact dual margin failed'
def run(src):
 global U,ETA
 assert len(src['T'])==len(src['s'])==3 and all(isinstance(a,int) for a in src['T'])
 assert all(s in (-1,1) for s in src['s'])
 U=[makeU(t,s) for t,s in zip(src['T'],src['s'])];ETA=F(src['ep'],1000);assert 0<=ETA<F(1,20)

 cross=crossrules();tot=dict.fromkeys(('Z','X','A','H','M','E'),0)
 def node(rows,cert):
  kind=cert[0];ordered=kind.endswith('O')
  if ordered:kind=kind[:-1]
  assert kind in tot;tot[kind]+=1
  if kind=='Z':assert len(cert)==2;leaf(rows,cert[1]);return
  assert len(cert)==3
  if kind=='E':qs=rimhinges(cert[1])
  else:
   if kind=='X':ff=cross[cert[1]]
   elif kind=='A':ff=arearows(cert[1])
   else:
    key,t=cert[1];ff=morph(star(key) if kind=='H' else miss(key),t)
   qs=[clean(neg(w)) for w in ff]
  assert len(qs)==len(cert[2])>0
  before=[]
  for k,(row,ch) in enumerate(zip(qs,cert[2])):
   node(rows+before+[row],ch)
   if ordered and (kind!='E' or k<4):before.append(tuple(-v for v in row))
 seen=[]
 for k,c in enumerate(cfgs()):
  if str(k) not in src['tree'] or src['tree'][str(k)] is None:
   assert len(sys.argv)>2 and sys.argv[2]=='partial','missing root';continue
  node(base(c),src['tree'][str(k)]);seen.append(k)
 assert len(seen)==48 or(len(sys.argv)>2 and sys.argv[2]=='partial')
 print('PASS:',len(seen),'of 48 charts, exact node types',tot,'roots',seen)
 print('half-angle numerators',src['T'],'denominator=1000 signs',src['s'],'spectral-norm radius',ETA)
if __name__=='__main__':
 import base64,zlib
 data=open(sys.argv[1],'rb').read()
 if data.lstrip()[:1]!=b'{':data=zlib.decompress(base64.b85decode(b''.join(data.split())))
 run(json.loads(data))
