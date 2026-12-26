#!/usr/bin/env python3
"""Pack standalone small triangle/square kernel certificates into bounded modules.
Run after make-sheets.js PROJECT FRESH_OUTPUT 34. Only the source granularity changes,
not any checked expression, candidate, layout, or proof. All output is ordinary Lean."""
from pathlib import Path
import sys,re,math,json
base=Path(sys.argv[1]);src=base/'audit/Sheets34';dst=base/'audit/Square34';dst.mkdir(exist_ok=True)
def fullname(x):return 'audit.Square34.'+x
limit=float(sys.argv[2]) if len(sys.argv)>2 else 7.0
def content(n):
 t=(src/(n+'.lean')).read_text()
 body=t.split('set_option maxHeartbeats 3000000\n',1)[1].rsplit('end CurvedJ3.AuditSheets34',1)[0].strip()
 dep=re.findall(r'^import audit\.Sheets34\.(\w+)',t,re.M)
 return body,dep
def weight(name,t):
 if re.fullmatch(r'D\d+_\d+',name):return .1
 if re.fullmatch(r'T\d+_\d+_\d+',name):return 1.35
 if re.fullmatch(r'E\d+_\d+',name):return 2.3
 es=re.findall(r' : readPod .*? \(\[[^\]]*\],\[([^\]]*)\]\) =',t)
 if es:
  total=0.
  for e in es:
   ns=[int(i) for i in e.split(',') if i];val=math.factorial(sum(ns))//math.prod(math.factorial(x) for x in ns)
   total+=.045+(.04*val)
  return total
 if 'prefixes : capPods' in t:return .45+.026*t.count('Merge c')
 return 1.
order=[]
names=sorted(src.glob('E*.lean'),key=lambda f:tuple(int(x) for x in f.stem[1:].split('_')))
for f in names:
 n=f.stem;idx,num=n[1:].split('_');seq=[];seen=set()
 def visit(u):
  if u in seen:return
  seen.add(u);s,ds=content(u)
  for d in ds:visit(d)
  seq.append((u,s))
 visit(n)
 chunks=[];scores=[];group=[];score=0.
 for u,s in seq:
  w=weight(u,s)
  if group and score+w>limit:chunks.append(group);scores.append(score);group=[];score=0.
  group.append((u,s));score+=w
 if group:chunks.append(group);scores.append(score)
 prev=None
 for k, group in enumerate(chunks):
  cur='C'+idx+'_'+num+'_'+str(k)
  head=('import '+(fullname(prev) if prev else 'audit.GapExclude')+'\n\n'+'namespace CurvedJ3.AuditSheets34\nopen CurvedJ3.AuditGap CurvedJ3.AuditPort\nset_option maxRecDepth 65536\nset_option maxHeartbeats 3000000\n')
  body='\n\n'.join(s for u,s in group)+'\n\nend CurvedJ3.AuditSheets34\n'
  (dst/(cur+'.lean')).write_text(head+body)
  prev=cur
 order.append((n,prev,len(chunks),sum(scores),max(scores)))
completion,_=content("Complete")
write=''.join('import '+fullname(z[1])+'\n' for z in sorted(order,key=lambda z:z[3]))+'\nnamespace CurvedJ3.AuditSheets34\nopen CurvedJ3.AuditGap CurvedJ3.AuditPort\nset_option maxRecDepth 65536\nset_option maxHeartbeats 3000000\n'+completion+'\nend CurvedJ3.AuditSheets34\n'
(dst/'Complete.lean').write_text(write)
print(json.dumps(order));print('membership-tested sources',1+sum(z[2] for z in order))
