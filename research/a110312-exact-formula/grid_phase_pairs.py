import sys,collections,math,hashlib
from itertools import product
def neg(x):return tuple(-a for a in x)
def add(x,y):return tuple(a+b for a,b in zip(x,y))
def sub(x,y):return tuple(a-b for a,b in zip(x,y))
def sq(x):
 a,b,c,d=x;f=c*c+2*d*d;g=2*c*d
 return (2*(a*a+2*b*b)-f+2*g,4*a*b+f-g,4*(a*c+2*b*d),4*(a*d+b*c))
def dvs(x):
 a,b,c,d=x;assert not(a%2 or c%2);return (b,a//2,d,c//2)
def rot(x):
 a,b=x[:4],x[4:];return dvs(sub(a,b))+dvs(add(a,b))
def canon(x):
 xs=[x]
 for _ in range(3):xs.append(rot(xs[-1]))
 return min(min(xs),*(neg(w) for w in xs))
def grouped():
 V=set()
 with open(sys.argv[1]) as f:
  for t in range(26):next(f)
  n=int(next(f).split()[-1])
  for row in f:V.add(tuple(map(int,row.split())))
 assert len(V)==n
 keep=set()
 while V:
  a=V.pop();ro=[a]
  for _ in range(3):ro.append(rot(ro[-1]))
  ro+=list(map(neg,ro))
  for v in ro:V.discard(v)
  keep.add(min(ro))
 H=collections.defaultdict(list)
 for v in keep:H[add(sq(v[:4]),sq(v[4:]))].append(v)
 return H,n,len(keep)
if __name__=='__main__':
 H,n,m=grouped()
 print('raw',n,'mod rotations',m,'norms',len(H),'multiplicities',sorted(collections.Counter(len(v) for v in H.values()).items()),'pairs',sum(len(v)*(len(v)-1)//2 for v in H.values()),flush=True)
