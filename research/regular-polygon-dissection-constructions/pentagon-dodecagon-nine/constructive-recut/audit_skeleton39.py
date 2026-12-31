"""Independent audit of the five corner-connected bodies (row 7, tau=39/50).
Reconstruct exact anchors using rational inequalities, not floating-point
assignment; test containment of every core/wedge by an independent boundary/
winding method, without relying on the supplied triangulation for the anchors.
Usage: audit_skeleton39.py BASE core_candidate39.json .
"""
from pathlib import Path
from fractions import Fraction
from decimal import Decimal
import sys,json
from functools import lru_cache
from collections import Counter
save=sys.argv[:];sys.path.insert(0,str(Path(__file__).resolve().parent))
import audit_nine_gap as U
H,A,U0=U.H,U.A,U.R.R
from field import SCALE,bounds
def rat(v):
 n=Fraction(v);return n.numerator*H.ONE/n.denominator
def center(p):return tuple(sum((v[i]for v in p),H.ZERO)/len(p)for i in (0,1))
def scale(p,c,t):return tuple(tuple(c[i]+t*(v[i]-c[i]) for i in (0,1))for v in p)
@lru_cache(45000)
def bound(x):
 lo=sum(w*bounds[i][0 if w>0 else 1]for i,w in x[1]);hi=sum(w*bounds[i][1 if w>0 else 0]for i,w in x[1]);n=x[0]*SCALE
 return (10**12*lo//n,-(-10**12*hi//n))
@lru_cache(80000)
def box(p):
 return tuple(min(bound(z[i])[0]for z in p)for i in (0,1))+tuple(max(bound(z[i])[1]for z in p)for i in (0,1))
def separate_boxes(p,q,weak=False):
 z=box(p);w=box(q)
 if weak:return any(z[i+2]<=w[i]or w[i+2]<=z[i]for i in (0,1))
 return any(z[i+2]<w[i]or w[i+2]<z[i]for i in (0,1))
ov=A.overlap
def seg(a,b,c,d):
 if separate_boxes((a,b),(c,d)):return False
 return ov(a,b,c,d)
def on(a,b,p):
 if separate_boxes((a,b),(p,)):return False
 return A.orient(a,b,p)==0 and all(not(p[i]<min(a[i],b[i])or max(a[i],b[i])<p[i])for i in (0,1))
A.overlap=seg;A.on=on;A.orient=lru_cache(80000)(A.orient)
def winding(p,x):
 n=0
 for a,b in A.edges(p):
  assert not A.on(a,b,x)
  if (x[1]-a[1]).sign()>=0 and b[1]>x[1] and A.orient(a,b,x)>0:n+=1
  if (x[1]-b[1]).sign()>=0 and a[1]>x[1] and A.orient(a,b,x)<0:n-=1
 return n
def touches_open_convex(a,b,p):
 if separate_boxes((a,b),p,True):return False
 lo,hi=H.ZERO,H.ONE
 for x,y in A.edges(p):
  d=A.diff(y,x);u=A.cross(d,A.diff(a,x));v=A.cross(d,A.diff(b,x))
  if u.sign()<=0 and v.sign()<=0:return False
  if u< H.ZERO:lo=max(lo,u/(u-v))
  if v< H.ZERO:hi=min(hi,u/(u-v))
 return lo<hi
def anchor(r,p):
 p=A.simple_ccw(p);x=center(p);assert winding(r,x)==1
 assert not any(touches_open_convex(a,b,p)for a,b in A.edges(r))
def strict_apart(p,q):
 if separate_boxes(p,q,True):return True
 return any(all(A.orient(a,b,x)<=0 for x in u)for t,u in ((p,q),(q,p))for a,b in A.edges(t))
def tris(r,tt):
 w=Counter()
 def count(i,j,s):w[min(i,j),max(i,j)]+=s if i<j else -s
 for i,j in A.edges(tuple(range(len(r)))):count(i,j,-1)
 out=[]
 for ids in tt:
  assert len(ids)==len(set(ids))==3 and all(type(i)==int and 0<=i<len(r)for i in ids)
  tri=tuple(r[i]for i in ids);assert A.orient(*tri)>0
  for i,j in A.edges(tuple(ids)):count(i,j,1)
  out.append(tri)
 assert len(out)==len(r)-2 and not any(w.values())
 return out
def main(filename):
 d=json.loads(Path(filename).read_text(),parse_float=Decimal);den=d['D'];ks='BCFIJ';alpha='ABCDEFGHIJ'
 aa,bb=U0.variants(U0.cells(7,39*H.ONE/50),0,1);s=dict(zip(alpha,aa));t=dict(zip(alpha,bb))
 G={k:H.Motion(*list(U0.matches(p,t[k]))[int(b)]) for (k,p),b in zip(s.items(),'0140000000')}
 for k,m in G.items():assert set(A.simple_ccw(tuple(U.rdata(m)(p)for p in s[k])))==set(t[k])
 old={k:{}for k in ks};cores={k:[]for k in ks};cw={k:[]for k in ks};dw={k:[]for k in ks}
 def put(k,key,v):
  for j,x in enumerate(v):old[k][key+(j,)]=x
 for i in ks:
  put(i,('N',i),scale(s[i],center(s[i]),H.ONE/25));cores[i].append(scale(s[i],center(s[i]),H.ONE/50))
 for color in ks:
  for label in ks+'H':
   put(color,('BS',label),s[label]);put(color,('BT',label),tuple(G[color].inv().apply(v)for v in t[label]))
 word1=d.get('source_corner_labels','JBBB');word2=d.get('target_corner_labels','BBBI');assert len(word1)==len(word2)==4 and set(word1+word2)<=set(ks)
 h=s['H'];marked=[]
 for j,x in enumerate(h):
  raw=(x,h[j-1],h[(j+1)%4]);z=scale(raw,x,H.ONE/1000);short=scale(raw,x,H.ONE/2000);u=word1[j];v=word2[j]
  put(u,('S',j),z);cw[u].append(short)
  target=lambda a:G['H'].apply(a);back=G[v].inv()
  put(v,('T',j),tuple(back.apply(target(a))for a in z));dw[v].append(tuple(target(a)for a in short));marked.append(target(x))
 assert set(marked)==set(t['H'])
 P={};Q={};alltri={};ttri={};eta=H.ONE/50000000
 for i in ks:
  choices={}
  for key,x,y in d['anchors'][i]:
   v=rat(x),rat(y);key=tuple(key);match=[p for token,p in old[i].items()if token[:-1]==key[:-1] and all(-eta<p[j]-v[j]<eta for j in (0,1))]
   assert len(match)==1;choices[key]=match[0]
  def coord(k):
   if k[0]=='R':return k[1]*H.ONE/den,k[2]*H.ONE/den
   if k[0]=='L':
    p,q=choices[tuple(k[1])],choices[tuple(k[2])];return scale((q,),p,k[3]*H.ONE/den)[0]
   return choices[tuple(k)]
  r=tuple(coord(k)for k in d['rings'][i]);assert tuple(A.simple_ccw(r))==r
  pp=tris(r,d['tris'][i]);m=U.rdata(G[i]);q=A.simple_ccw(tuple(m(x)for x in r))
  assert U.area([r])==U.area([q]);P[i]=r;Q[i]=q;alltri[i]=pp;ttri[i]=[A.simple_ccw(tuple(m(v)for v in tri))for tri in pp]
  for p in cores[i]+cw[i]:anchor(r,p)
  for p in dw[i]:anchor(q,p)
  print('native and corner subsets',i,len(r),'ccw/k=+1',len(cores[i])+len(cw[i])+len(dw[i]),flush=True)
 for i in 'ADEG':P[i]=A.simple_ccw(s[i]);Q[i]=A.simple_ccw(t[i]);alltri[i]=[P[i]];ttri[i]=[Q[i]]
 for parent,pp,cc in ((A.regular(H.pent,5),P,alltri),(A.regular(H.D,12),Q,ttri)):
  seen=[]
  for k in pp:
   assert all(A.orient(a,b,v)>=0 for v in pp[k]for a,b in A.edges(parent))
   assert all(strict_apart(x,y)for x in cc[k]for y in seen);seen.extend(cc[k])
 used=U.area([P[i]for i in ks]);free=U.area([s[i]for i in ks+'H'])
 assert H.ZERO<used<free and len(P)==len(Q)==9
 if Path(filename).name=='core_candidate39.json':assert 1511*H.ONE<10**6*used/free<1513*H.ONE
 if Path(filename).name=='core_grown39.json':assert 7266*H.ONE<10000*used/free<7268*H.ONE
 if Path(filename).name=='core_near39.json':assert 8586*H.ONE<10000*used/free<8587*H.ONE
 print('corner owners',word1,word2,flush=True)
 print('5 cores, 8 corner wedges; certified 5 disks within residual, fraction',float(used/free),'residual area',float(free),'uncovered parent area',float(free-used),flush=True)
if __name__=='__main__':main(save[2])
