#!/usr/bin/env python3
"""Reproduce Round 10 from the committed Round 09 separator list.
Run in any directory: python3 reproduce.py [--verify-only] [workdir]
Requires Python 3.8+, g++ with __int128 and Boost header <bits/stdc++.h> (GCC).
The final proof uses no SMT, Shapely, floating-point feasibility or optimizer.
"""
import csv,collections,hashlib,re,subprocess,sys,tarfile
from pathlib import Path
HERE=Path(__file__).resolve().parent
PREV=HERE.parent/'round-09'
PAIRS=[(2,1),(3,1),(3,2),(4,1),(5,1),(6,1),(8,1),(10,1)]
EXPECTED={(2,1):(6904,134390,3773,38812,28000,62),(3,1):(72,1012,14,297,170,61),(3,2):(8,858,22,323,88,0),(4,1):(2272,6306,18,3388,883,0),(5,1):(28,136,0,40,42,0),(6,1):(1401,1911,0,1367,289,0),(8,1):(585,585,0,280,305,0),(10,1):(5,5,0,5,0,0)}
FIELDS=('input','boxes','cover','holes','collisions','separators')
def read(path):
 with path.open() as f:return list(csv.DictReader(f))
def run(args,output,log):
 with output.open('wb') as fo,log.open('wb') as fe:subprocess.run([str(x) for x in args],stdout=fo,stderr=fe,check=True)
def logtotal(path):
 line=path.read_text().strip().splitlines()[-1];assert line.startswith('TOTAL '),(path,line)
 return {k:int(v) for k,v in re.findall(r'(\w+)=(\d+)',line)}
def verify(work):
 initial=read(work/'slice_image.csv');rows=read(work/'shift_boxes.csv');assert len(initial)==len(rows)==11275
 old=collections.Counter(tuple(x.values()) for x in initial);new=collections.Counter(tuple(list(x.values())[:8]) for x in rows);assert old==new
 counts=collections.Counter((int(x['m']),int(x['k'])) for x in rows);assert counts==collections.Counter({k:v[0] for k,v in EXPECTED.items()})
 a=collections.Counter(tuple(x.items()) for x in rows if (x['m'],x['k'])==('2','1'));b=collections.Counter()
 for p in sorted(work.glob('input21_*.csv')):
  if not p.name.endswith('-out.csv'):b.update(tuple(x.items()) for x in read(p))
 assert a==b
 totals=collections.defaultdict(collections.Counter)
 names=[f'fiber{m}{k}' for m,k in PAIRS if m!=2]+[p.stem for p in sorted(work.glob('input21_*.csv')) if not p.name.endswith('-out.csv')]
 for stem in names:
  kv=logtotal(work/(stem+'.log'));pair=kv.pop('m'),kv.pop('k');assert kv['survivors']==kv['limited']==0
  output=work/(stem+('-out.csv' if pair==(2,1) else '.csv'));assert not read(output)
  assert 2*sum(kv[x] for x in FIELDS[2:])==kv['boxes']+kv['input'];totals[pair].update(kv)
 for pair in PAIRS:
  actual=tuple(totals[pair][f] for f in FIELDS);assert actual==EXPECTED[pair],(pair,actual,EXPECTED[pair]);print(*pair,*actual,0,0)
 t=sum(totals.values(),collections.Counter());assert t['input']==11275 and t['boxes']==145203
 print('TOTAL',*(t[f] for f in FIELDS),0,0)
 print('All 8 geometries excluded; every terminal leaf accounted for; no unprocessed or unresolved boxes.')
def reproduce(work):
 work.mkdir(parents=True,exist_ok=True)
 with tarfile.open(PREV/'results.tar.gz') as tf:
  match=[m for m in tf.getmembers() if Path(m.name).name=='separator.csv'];assert len(match)==1
  data=tf.extractfile(match[0]).read();(work/'separator.csv').write_bytes(data)
 assert len(read(work/'separator.csv'))==12616
 for name in ('slice_image','shift_boxes','fiber_hall'):
  subprocess.run(['g++','-O3','-std=c++17','-I'+str(PREV),str(HERE/(name+'.cpp')),'-o',str(work/name)],check=True)
 run([work/'slice_image',work/'separator.csv',128],work/'slice_image.csv',work/'slice_image.log')
 run([work/'shift_boxes',work/'slice_image.csv',128],work/'shift_boxes.csv',work/'shift_boxes.log')
 rows=read(work/'shift_boxes.csv');groups=collections.defaultdict(list)
 for row in rows:
  if (row['m'],row['k'])==('2','1'):groups[row['sh'],row['ss']].append(row)
 for (a,b),rs in groups.items():
  for i in range(0,len(rs),500):
   p=work/f'input21_{a}_{b}_{i//500}.csv'
   with p.open('w',newline='') as f:
    wr=csv.DictWriter(f,fieldnames=list(rs[0]));wr.writeheader();wr.writerows(rs[i:i+500])
   run([work/'fiber_hall',p,2,1,64,300000,8,12],work/(p.stem+'-out.csv'),work/(p.stem+'.log'))
 for m,k in PAIRS:
  if m==2:continue
  p=f'fiber{m}{k}';run([work/'fiber_hall',work/'shift_boxes.csv',m,k,64,300000,8,12],work/(p+'.csv'),work/(p+'.log'))
 verify(work)
if __name__=='__main__':
 verify_only='--verify-only' in sys.argv;args=[x for x in sys.argv[1:] if x!='--verify-only'];work=Path(args[0]).resolve() if args else HERE/'reproduced'
 (verify if verify_only else reproduce)(work)
