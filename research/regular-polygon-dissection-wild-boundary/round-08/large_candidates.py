import csv,sys
from math import isqrt
from fractions import Fraction
# enumerate only large period, no smaller-period expansion
threshold=int(sys.argv[1]) if len(sys.argv)>1 else 10
f=sys.argv[2] if len(sys.argv)>2 else '/mnt/data/round06/vertical_candidates.csv'
print('family,P,Q,J,Y,k')
for row in csv.DictReader(open(f)):
 fam=row['family'];a,b,l,h,step=[int(row[k]) for k in ('first','den','second_min','second_max','step')]
 if fam=='triangle':continue
 if fam=='hex-vertex-up':
  if (3*a)%b:continue
  P,Q=b*b,a*a
  if P*threshold**2>=Q:
   for k in range(l,h+1,step):print(f'0,{P},{Q},{a},{b},{k}')
 elif fam=='hex-side-horizontal':
  if a%2:continue
  P,Q=12,a*a
  if P*threshold**2>=Q:
   for k in range(l,h+1,step):print(f'1,{P},{Q},{a},0,{k}')
 elif fam=='hex-generic':
  J=a
  if J*J>9*threshold**2:continue
  for Y in range(l,h+1,step):
   D=J*J+3*Y*Y
   if D>9*threshold**2:break
   km=isqrt(isqrt((D*D-1)//12))
   for k in range(1,km+1):print(f'2,9,{D},{J},{Y},{k}')
