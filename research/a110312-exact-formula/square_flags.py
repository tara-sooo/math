from itertools import permutations, combinations, product
from collections import Counter,defaultdict
import sympy as sp
S=lambda x:sp.Rational(x)
# word of vertices on four sides. 0..3 original tips; 4 and 5 opposite roots, 6,7 added cuts
def all_rims():
 for i in range(4):
  for j in range(i,4):
   flats=[[],[],[],[]]
   flats[0].append(4); flats[2].append(5); flats[i].append(6); flats[j].append(7)
   for orders in product(*[list(permutations(a)) for a in flats]):
    # canonically order added points when both in same side
    if i==j and orders[i].index(6)>orders[i].index(7):continue
    rim=tuple(a for k,o in enumerate(orders) for a in (k,)+o)
    yield rim
def pairings(todo):
 if not todo:yield ();return
 a=todo[0]
 for i,b in enumerate(todo[1:],1):
  for rest in pairings(todo[1:i]+todo[i+1:]):
   yield ((a,b),)+rest
pairs=list(pairings(tuple(range(8))))
def lengthpoly(A):
 M=sp.Matrix(A); r=sp.Matrix([1]*4); N=M.nullspace()
 if M.row_join(r).rank()>M.rank():return 
 # support bounded by row sums: x>0 possible iff average all nonnegative vertices >0
 ve=set()
 for free in combinations(range(4),M.rank()):
  sub=M[:,list(free)]
  if sub.rank()<len(free) or sub.row_join(r).rank()>sub.rank():continue
  xs=list(sub.gauss_jordan_solve(r)[0])
  if min(xs)<0:continue
  v=[0]*4
  for i,x in zip(free,xs):v[i]=x
  ve.add(tuple(v))
 if ve and all(max(v[i] for v in ve)>0 for i in range(4)):return tuple(sorted(ve))
cache={}
def run():
 cnt=Counter();by=defaultdict(list)
 for rim in all_rims():
  edges=[(x,rim[(j+1)%8]) for j,x in enumerate(rim)]
  side=[None]*8
  for i in range(8): side[i]=rim[i] if rim[i]<4 else side[i-1]
  tcnt=0
  for u in pairs:
   A=[[0]*4 for i in range(4)]
   for d,(a,b) in enumerate(u): A[side[a]][d]+=1;A[side[b]][d]+=1
   ma=tuple(tuple(r) for r in A); 
   if ma not in cache:cache[ma]=lengthpoly(A)
   ve=cache[ma]
   if not ve:continue
   for rev in product(range(2),repeat=4):
    links=[[] for _ in range(8)]
    for d,((a,b),f) in enumerate(zip(u,rev)):
     for x,y in zip(edges[a],edges[b][::1-2*f]):
      links[x].append((y,d));links[y].append((x,d))
    # Each 6,7 is connected with two distinct tips, and these tips connected to each other.
    Ts=[];good=True
    for f in [6,7]:
     xy=links[f]; (x,e),(y,h)=xy
     if x>=4 or y>=4 or x==y:good=False;break
     k=[v for w,v in links[x] if w==y]
     if len(k)!=1:good=False;break
     Ts.append((k[0],e,h))
    if not good:continue
    ty='sing' if links[4][0][0]==4 else 'double'
    if not (all(x==4 for x,d in links[4]) and all(x==5 for x,d in links[5])) and not all(x==5 for x,d in links[4]):raise Exception('comp')
    label=tuple(tuple(tuple(v[t] for t in T) for T in Ts) for v in ve)
    by[(ty,len(ve),label)].append((rim,u,rev,ve,tuple(Ts)))
    cnt[(ty,len(ve))]+=1
 return cnt,by
if __name__=='__main__':
 cnt,by=run();print(cnt,'types',len(by));
 for (t,l,label),w in by.items():print(t,l,len(w),label,w[0][:3])
