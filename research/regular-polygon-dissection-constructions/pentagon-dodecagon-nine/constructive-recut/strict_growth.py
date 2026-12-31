"""Replay a physical augmentation of the common H/J piece with exact K coordinates."""
from strict_pin156 import *
from functools import lru_cache
from fractions import Fraction
def prep(): 
 for tag,aa,bb,mm in instances():
  if tag=='7101':break
 X,=[p for p in set(aa[7])&set(aa[9]) if app(mm[7][0],p)==app(mm[9][0],p)];Y=app(mm[9][0],X);rr=(-(cos36+r3*sin36)/2,(r3*cos36-sin36)/2);f=sub(Y,lin(rr,X)),rr,1
 G={i:mm[k][3 if k==2 else 0]for i,k in zip('BCFI',[1,2,5,8])};G['J']=f
 S={i:[aa[k]]for i,k in zip('BCFI',[1,2,5,8])};S['J']=[noflat(clip(aa[i],ap(iv(f),bb[j])))for i in(7,9)for j in(7,9)];S['J']=[p for p in S['J']if p]
 R=[aa[k]for k in (1,2,5,7,8,9)];T=[bb[k]for k in (1,2,5,7,8,9)]
 return R,T,S,G
@lru_cache(None)
def bx(p):return tuple(fun(x[j]for x in p)for j in range(2)for fun in(min,max))
def may(p,q):
 a,b=bx(p),bx(q);return a[1]>b[0]and b[1]>a[0]and a[3]>b[2]and b[3]>a[2]
def cnv(p):
 p=noflat(p);return p if not p or twice(p).sign()>0 else p[::-1]
def intr(A,B):
 out=[]
 for a in A:
  for b in B:
   if not may(a,b):continue
   p=cnv(clip(a,b))
   if p:out.append(p)
 return out
def difference(A,B):
 p0=A
 for b in B:
  xs=[]
  for a in p0:
   xs.extend(minusConv(a,b)) if may(a,b)else xs.append(a)
  p0=xs
 return [cnv(a) for a in p0 if a]
def components(A):
 if not A:return[]
 vs,f=arrangement(A);own={};groups=list(range(len(A)))
 def rt(x):
  while groups[x]!=x:groups[x]=groups[groups[x]];x=groups[x]
  return x
 for i,z in enumerate(f):
  for a,b in edges(z):
   if (b,a)in own:groups[rt(i)]=rt(own[b,a])
   own[a,b]=i
 out=defaultdict(list)
 for i,z in enumerate(A):out[rt(i)].append(z)
 return list(out.values())
def area(A):return sum((twice(p)/2 for p in A),ZERO)
def cent(A):
 a=area(A);ux=uy=ZERO
 for p in A:
  for v,w in edges(p):
   z=det(v,w);ux+=(v[0]+w[0])*z;uy+=(v[1]+w[1])*z
 return ux/(6*a),uy/(6*a)
def numdist(z,q):return sum((float(x)-y)**2 for x,y in zip(z,q))
def toside(E,G):return{c:[ap(G[c],p)for p in v]for c,v in E.items()}
def flat(E):return [p for z in E.values()for p in z]
def pickpart(cells,keyx,anchor):
 if keyx[0]=='whole':return cells
 loop,ar=certify_union(cells);c=cent(cells);q0=Fraction(str(keyx[2]));t=ONE*q0.numerator/q0.denominator;out=[]
 if keyx[0]=='wedge':
  for i,v in enumerate(loop):
   nxt,old=loop[(i+1)%len(loop)],loop[i-1];z=ccw((v,add(v,times(t,sub(nxt,v))),add(v,times(t,sub(old,v)))));out.append(z)
 elif keyx[0]=='edge':
  for v,w in edges(loop):
   mid=times(ONE/2,add(v,w));z=ccw((v,w,add(mid,times(t,sub(c,mid)))));out.append(z)
 else:raise ValueError(keyx)
 pp=[p for p in out if numdist(cent([p]),anchor)<1e-10];assert len(pp)==1,(keyx,anchor,len(pp));P=pp[0];assert not difference([P],cells);return[P]

def triang(pp):
 poly0=list(ccw(pp));tri=[]
 while len(poly0)>3:
  for i,z in enumerate(poly0):
   a,b=poly0[i-1],poly0[(i+1)%len(poly0)];ear=(a,z,b)
   if twice(ear).sign()<=0:continue
   if any(all(cr(v,w,pt).sign()>=0 for v,w in edges(ear)) for pt in poly0 if pt not in ear):continue
   tri.append(ear);poly0.pop(i);break
  else:raise AssertionError('no ear')
 tri.append(tuple(poly0));assert area(tri)==twice(pp)/2;return tri

def run(rec):
 U,V,E,G=prep();L=list(G);invs={c:iv(g)for c,g in G.items()}
 resume=os.environ.get('PIN_RESUME');done=0
 if resume:
  pr=json.loads(Path(resume).read_text());done=len(pr['ops']);assert pr['ops']==rec['ops'][:done]
  dec=lambda x:K(x[0],tuple(tuple(t)for t in x[1]));E={k:triang(tuple(tuple(dec(x)for x in pt)for pt in poly))for k,poly in pr['source'].items()}
 for kk,act in enumerate(rec['ops'][done:],done):
  side,c,target,count,keyx,qx,qy,px,py=act['move'];old=area(flat(E));T=toside(E,G)
  A,B,S,W,maps=(E,T,U,V,G) if not side else(T,E,V,U,invs);back={c:iv(g)for c,g in maps.items()}
  free=difference(S,flat(A));dom=W if target=='*' else difference(W,flat(B)) if target=='H' else B[target]
  cand=components(intr(free,[ap(back[c],p)for p in dom]));cc=[p for p in cand if numdist(cent(p),(qx,qy))<5e-11];assert len(cc)==1,(kk,qx,qy,[(list(map(float,cent(q))),float(area(q)))for q in cand]);P=pickpart(cc[0],keyx,(px,py));assert numdist(cent(P),(px,py))<1e-9
  D=[ap(maps[c],q)for q in P];assert not difference(D,W) and not intr(D,B[c]);N={}
  for k in L:
   N[k]=(A[k]+P if k==c else difference(A[k],[ap(back[k],q)for q in D]))
   assert certify_union(N[k])[0]
  E=N if not side else toside(N,invs);T=toside(E,G)
  for sets,parent in ((E,U),(T,V)):
   for j,k in enumerate(L):
    assert not difference(sets[k],parent)
    for c0 in L[:j]:assert not intr(sets[c0],sets[k])
  a=area(flat(E));assert a==area(flat(T))and (a-old).sign()>=0
  print('verified step',kk+1,'area gain',float(a-old),'remaining',float(area(U)-a),'vertices',[len(certify_union(E[i])[0])for i in L],flush=True)
 loops={k:certify_union(pp)[0]for k,pp in E.items()};left=area(U)-area(flat(E));return dict(motions=G,source=loops,target={k:ap(G[k],p)for k,p in loops.items()},remaining=left,ops=rec['ops'])
if __name__=='__main__':
 import argparse
 ap0=argparse.ArgumentParser();ap0.add_argument('recipe');ap0.add_argument('upto',type=int,nargs='?');ap0.add_argument('--out')
 args=ap0.parse_args();data=json.loads(Path(args.recipe).read_text());n=args.upto if args.upto is not None else len(data['ops']);data['ops']=data['ops'][:n];out=run(data)
 if args.out:Path(args.out).write_text(json.dumps(out,separators=(',',':')))
 print('exact 156-degree growth replay',n,'remaining area',float(out['remaining']),'NOT a complete dissection',flush=True)
