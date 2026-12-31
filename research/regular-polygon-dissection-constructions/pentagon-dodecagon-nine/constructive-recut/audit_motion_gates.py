"""Corner and directed supporting-line gates, by short words with no search.
Usage: python3 audit_motion_gates.py BASE seammax-2.json
       python3 audit_motion_gates.py BASE corner_pin_J_exact.json --gated-j
Parents are labelled by geometry.pent (0..4) and geometry.D (5..16).
A word starting in the pentagon uses g, g^-1, ...; starting in the
dodecagon it uses g^-1, g, ... . Equal terminal points/lines imply an
orbit link. A line (outward unit normal n, signed offset d=n*x) transforms
as (R n,d+(R n)*t). Negating both n and d reverses the same support.
These are necessary gates; success does not certify any full dissection.
"""
import sys,json
from pathlib import Path
base=Path(sys.argv[1]);sys.path.insert(0,str(base/'recut'))
import geometry as P
from field import ZERO,ONE,K
def pt(p):return tuple(K(v[0],tuple(map(tuple,v[1])))for v in p)
def inv(g):
 (x,y),(a,b),s=g;return ((-a*x-b*y,s*(b*x-a*y)),(a,-s*b),s)
def linear(g,n):
 (a,b),s=g[1:];x,y=n;return a*x-s*b*y,b*x+s*a*y
def act(g,v,kind):
 off=g[0];n=linear(g,v[:2])
 if kind=='point':return P.add(off,n)
 return (*n,v[2]+P.dot(n,off))
# root1, word1, root2, word2
point8='3 A 2 D;4 G 0 I;6 D 5 F;9 C 7 F;9 E 5 F;10 B 5 F;10 C 8 E;11 B 8 E;14 G 13 B;15 G 12 B;16 F 7 D;12 BC 5 DE;13 BC 12 CB'
globalpts='1 I 0 G;3 A 2 D;4 G 0 I;6 D 5 F;9 C 7 F;9 E 5 F;10 B 5 F;10 C 8 E;11 B 8 E;12 G 5 C;13 G 10 F;14 C 12 F;15 B 12 F;16 F 7 D;2 CJBJGI 0 CJBJIG'
gated='1 J 0 F;2 J 1 F'
lines='8 C 6 F;9 B 5 F;11 E 7 B;12 C 10 E;13 B 5 E;14 C 12 F;15 B 11 F;16 E 6 C;17 I 4 G;19 A 2 D;20 A 3 E;23 D 16 F;24 D 9 C;25 E 10 B;3 AD 1 IG'
def classes(states,N):return sorted({tuple(sorted(v))for v in states[:N]})
def replay(Z,m,text,kind,physical=False):
 M=m,{k:inv(v)for k,v in m.items()};pol=P.ccw(P.pent),P.ccw(P.D)
 S=[{i}for i in range(len(Z))]
 def run(i,w):
  x=Z[i];s=int(i%17>=5)
  for k in w:
   x=act(M[s][k],x,kind);s=1-s
   if physical:
    assert kind=='point' and all(P.det(P.sub(b,a),P.sub(x,a)).sign()>=0 for a,b in P.edges(pol[s]))
  return x,s
 for row in text.split(';'):
  i,w,j,v=row.split();i,j=int(i),int(j)
  pairs=[(i,j)] if kind=='point'else [(i,j),((i+17)%34,(j+17)%34)]
  for a,b in pairs:
   assert run(a,w)==run(b,v),(row,a,b)
   g=S[a]|S[b]
   for k in g:S[k]=g
 return S
def run(filename,alternative=False):
 rec=json.loads(Path(filename).read_text());M={k:(pt(t),pt(r),s)for k,(t,r,s)in rec['motions'].items()}
 assert len(M)==9 and all(s in (1,-1)and P.dot(r,r)==ONE for t,r,s in M.values())
 points=list(P.pent)+list(P.D);expected=[tuple(range(5)),tuple(range(5,17))]
 inside=replay(points,M,point8,'point',True)
 assert classes(inside,17)==[(0,4),(1,),(2,3),tuple(range(5,17))]
 full=replay(points,M,point8+';'+gated if alternative else globalpts,'point',alternative)
 assert classes(full,17)==expected
 roots=[]
 for par,sz in ((P.pent,P.s),(P.D,P.d)):
  for a,b in P.edges(P.ccw(par)):
   x,y=P.sub(b,a);n=(y/sz,-x/sz);assert P.dot(n,n)==ONE
   roots.append((*n,P.dot(n,a)))
 roots+= [tuple(-v for v in q)for q in roots]
 S=replay(roots,M,lines,'support');cls=classes(S,34)
 for q in cls:assert sum(i<5 for i in q)==sum(17<=i<22 for i in q) and sum(5<=i<17 for i in q)==sum(i>=22 for i in q)
 assert all(i+17 in S[i] for i in (1,2,3))
 parallel=[];direct=[]
 for k,m in M.items():
  for i,(a,b)in enumerate(P.edges(P.pent)):
   a,b=act(m,a,'point'),act(m,b,'point');e=P.sub(b,a);t=P.dot(e,e)
   for j,(c,d)in enumerate(P.edges(P.D)):
    if P.det(e,P.sub(d,c)):continue
    parallel.append((k,i,j))
    if P.det(e,P.sub(c,a)):continue
    u=P.dot(e,P.sub(c,a));v=P.dot(e,P.sub(d,a))
    if max(ZERO,min(u,v))<min(t,max(u,v)):direct.append((k,i,j))
 if not alternative:assert parallel==[('J',0,4),('J',0,10)] and not direct
 print('corner gate: 5 P and all 12 D connected; all steps inside parents:',alternative)
 print('support gate: all signed parent edge counts cancel; P lines 1,2,3 self-reverse.')
 print('direct positive boundary overlaps',direct,'; parallel edge pairs',parallel)
if __name__=='__main__':run(sys.argv[2],'--gated-j' in sys.argv)
