import csv,sys
from pathlib import Path
base=Path(sys.argv[1]) if len(sys.argv)>1 else Path(__file__).resolve().parent.parent
def folder(n):
 p=base/f'round-{n:02}'
 return p if p.exists() else base/f'round{n:02}'
files=[folder(7)/f for f in ['hex_filter.csv','hex_support_500.csv','hex_support_1000.csv']]+[folder(8)/f'refine_{n}.csv' for n in [200,500,1000,1500]]
masks=[]
for f in files:
 rows=list(csv.DictReader(open(f)));den=int(rows[0]['den']);B=int(rows[0]['bin_scale']); masks.append((den,B,{(int(r['hex_bin']),int(r['square_bin'])) for r in rows if r['status']=='excluded'}))
res=[]
for row in csv.DictReader(open(folder(6)/'vertical_candidates.csv')):
 if row['family']!='hex-side-horizontal':continue
 N=int(row['first']);km=int(row['second_max'])
 if N%2 or 12*140**2<=N*N:continue
 for k in range(1,km+1):
  # R=2*12*k²/(3√3 N²)
  def less(a,b):return 4*12**2*b*b*k**4<27*N**4*a*a
  assert less(1,1)
  if not(less(384,N*N) or not less(N*N-384,N*N)):continue
  fail=False
  for den,B,mask in masks:
   if 12*den**2>N*N:continue
   for j in range(3*B//4):
    # test min(R,1-R) < (j+1)^2/B², no equality
    if less((j+1)**2,B*B) or not less(B*B-(j+1)**2,B*B):break
   if (B//2-1,j) in mask:fail=True;break
  if not fail:res.append((N//2,k))
print(len(res),len(set(m for m,k in res)),min(m for m,k in res),max(m for m,k in res));
with open(sys.argv[2] if len(sys.argv)>2 else 'candidates.csv','w') as f:
 f.write('m,k\n');f.writelines(f'{m},{k}\n' for m,k in res)
