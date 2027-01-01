import itertools as I

def rims(n,k,f):
 N=n+k+f
 seen=set()
 for tips in I.combinations(range(1,N),n-1):
  tips={0,*tips}
  for aa in I.combinations([i for i in range(N) if i not in tips],k):
   A=set(aa)
   if any((i+1)%N in A for i in A):continue
   s=''.join('T' if i in tips else 'A' if i in A else 'F' for i in range(N))
   s=min((v+v)[i:i+N] for v in [s,s[::-1]] for i in range(N) if v[i]=='T')
   seen.add(s)
 return sorted(seen)
if __name__=='__main__':
 import sys
 fn=sys.argv[1]
 with open(fn,'w')as f:
  for k in range(5):
   for t in range(5):
    a=rims(8,k,t); b=rims(4,4-k,4-t)
    for h,s in I.product(a,b):f.write(h+' '+s+'\n')
