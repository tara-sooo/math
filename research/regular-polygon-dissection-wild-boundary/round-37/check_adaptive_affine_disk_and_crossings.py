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
 assert k0==len(iv);i1,j1,k1=trio;assert len(set(trio))==3 and all(0<=t<len(R) for t in trio)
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
 cross=crossrules();tot=[0]*3
 def node(rows,cert):
  kind=cert[0]
  if kind=='Z':assert len(cert)==2;leaf(rows,cert[1]);tot[0]+=1;return
  assert kind in ('X','A') and len(cert)==3
  ff=cross[cert[1]] if kind=='X' else arearows(cert[1])
  tot[1 if kind=='X' else 2]+=1
  assert len(ff)==len(cert[2])>0
  # True feasibility is in at least one weak complement of the sufficient rows.
  for row,ch in zip(ff,cert[2]):node(rows+[clean(neg(row))],ch)
 assert len(src['tree'])==48
 for k,c in enumerate(cfgs()):node(base(c),src['tree'][str(k)])
 print('PASS: 48 charts, exact contradictory leaves',tot[0],'physical-crossing nodes',tot[1],'adaptive disk-area nodes',tot[2])
 print('rational half-angle numerators',src['T'],'denominator 1000; signs',src['s'],'spectral-norm radius',ETA)
if __name__=='__main__':run(json.load(open(sys.argv[1])))
