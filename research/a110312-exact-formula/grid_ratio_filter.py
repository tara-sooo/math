import sys,math,collections,json
from grid_phase_pairs import grouped,add,sub,neg
def mul2(x,y):
 a,b,c,d=x;e,f,g,h=y
 A=a*e+2*b*f;B=a*f+b*e;C=c*g+2*d*h;D=c*h+d*g
 E=a*g+2*b*h+c*e+2*d*f;F=a*h+b*g+c*f+d*e
 return (2*A-C+2*D,2*B+C-D,2*E,2*F)
def inv(n):
 a,b,c,d=n;t=(a,b,-c,-d);p,q,z,w=mul2(n,t);assert z==w==0
 return mul2(t,(p,-q,0,0)),p*p-2*q*q
def rat(R,I,q):
 v=R+I+(q,);g=math.gcd(*v);g=g if q>0 else -g
 return tuple(t//g for t in v)
def ratio(v,w,iv):
 x,y=v[:4],v[4:];X,Y=w[:4],w[4:];d,q=iv
 A=add(mul2(x,X),mul2(y,Y));B=sub(mul2(y,X),mul2(x,Y))
 return rat(mul2(A,d),mul2(B,d),2*q)
def rot(x):
 a,b,c,d=x;return (2*b,a,2*d,c)
def twist(v):
 x,y=v[:4],v[4:8];return rat(rot(sub(x,y)),rot(add(x,y)),2*v[8])
def invsign(v):return v[:4]+neg(v[4:8])+(v[8],)
def variants(v):
 out=[]
 for i in range(8):
  out+=[v,invsign(v)];v=twist(v)
 return out
def prefilter(v):
 a,b,c,d,e,f,g,j,q=v
 if c==d==g==j==0:return 'base'
 n0=c*c+2*d*d+g*g+2*j*j;n1=2*(c*d+g*j)
 u=abs(n0*n0-2*n1*n1);assert u>0
 def nu2(x):return (x&-x).bit_length()-1
 if nu2(u)-4*nu2(q)>16:return 'dyadic'
 vv=u
 gc=math.gcd(vv,2*q)
 while gc>1:vv//=gc;gc=math.gcd(vv,2*q)
 if vv>1:return 'odd'
 return 'kept'
if __name__=='__main__':
 H,n,m=grouped();phases=set();enc=collections.Counter()
 for norm,vals in H.items():
  ii=inv(norm)
  for i,v in enumerate(vals):
   for w in vals[i+1:]:
    z=ratio(v,w,ii)
    phases.add(min(variants(z)))
 stats=collections.Counter(prefilter(v) for v in phases);sur=sorted(v for v in phases if prefilter(v)=='kept')
 print('raw',n,'canonical vectors',m,'norm pools',len(H),'pairs',sum(len(v)*(len(v)-1)//2 for v in H.values()),'phase classes',len(phases),'filtered',dict(stats),flush=True)
 print('degree4 variants/total classes',collections.Counter(sum(1 for a in variants(v)[::2] if a[2]==a[3]==0 and a[1]!=0) for v in sur),flush=True)
 outsys=sys.argv[2] if len(sys.argv)>2 else 'grid_phase_survivors.json';open(outsys,'w').write(json.dumps(sur,separators=(',',':'))+'\n')
