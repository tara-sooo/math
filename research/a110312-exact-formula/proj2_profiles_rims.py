import sys,itertools as I
from cross_labels_rims import rims
W=int(sys.argv[1])
assert W in (4,6)
for k in range(3):
 for f in range(W-1):
  for h,s in I.product(rims(8,k,f),rims(4,2-k,W-2-f)):
   print(h,s)
