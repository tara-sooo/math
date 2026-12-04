import zipfile,json,hashlib,collections,sys
from pathlib import Path
z=zipfile.ZipFile(sys.argv[1])
assert hashlib.md5(Path(sys.argv[1]).read_bytes()).hexdigest()=="dfb4dad57bbad7f1853acb43873437ab"
load=lambda p:json.loads(z.read(p))
a=json.loads(Path(sys.argv[2]).read_text())
def components(m,b):
 E=[(i,(i+1)%6) for i in range(6)]+[(6+i,6+(i+1)%7) for i in range(7)]+[(14,13),(13,15),(14,15)]
 g=[[] for _ in range(16)]
 for k,(e,f) in enumerate(m):
  for j in range(2):
   u,v=E[e][j],E[f][j^((b>>k)&1)];g[u].append(v);g[v].append(u)
 unseen=set(range(16));out=[]
 while unseen:
  s={min(unseen)};q=list(s)
  for v in q:
   for w in g[v]:
    if w not in s:s.add(w);q.append(w)
  unseen-=s;out.append(s)
 return out
def anchor(m,b,sc):
 c=components(m,b); y=next(s for s in c if 0 in s)
 assert {0,2,4}<=y and not y&sc
 assert sorted(len(s&sc) for s in c if s&sc)==[2,2]
 return all(s&({0,2,4}|sc) for s in c)
for k in a['D1D7']['keys']:
 assert anchor(k['pairs'],k['bits'],{6,8,10,12})
 assert {7,9,11,13}<=next(s for s in components(k['pairs'],k['bits']) if 0 in s)
 assert k['pairs'][0]==[12,15]
forest=phase=0
for k in a['D2D11']['kept']:
 m,b=k['m'],k['b']
 if anchor(m,b,{6,9,10,12}):forest+=1;continue
 phase+=1
 assert [7,15] in m
 d=[0,0,8,8,16,16,0,0,0,6,12,12,18]
 assert any(e<6 and f<6 and d[e]==d[f] and b>>i&1 for i,(e,f) in enumerate(m))
 assert any(6<=e<f<13 and not(b>>i&1) for i,(e,f) in enumerate(m))
 assert any(e<6<=f<13 for e,f in m)
assert (forest,phase)==(120,48)
owner=[0,1,1,2,2,0]
for ch in a['E13']:
 for k in ch['phaseOwner']:
  tt=[{owner[e],owner[f]} for e,f in k['m'] if f<6]
  assert tt and not set.intersection(*tt)
# D12: verify phase rank, actual improper path and the complete half-edge symmetry orbit.
E=[(i,(i+1)%6) for i in range(6)]+[(6+i,6+(i+1)%7) for i in range(7)]+[(14,13),(13,15),(14,15)]
def sig(k,p):
 out=[]
 for i,(e,f) in enumerate(k['m']):
  for j in range(2):
   es=[]
   for x,t in [(e,j),(f,j^((k['b']>>i)&1))]:
    v=tuple(p[u] for u in E[x]);h=next(i for i,w in enumerate(E) if set(w)==set(v))
    es.append(2*h+E[h].index(v[t]))
   out.append(tuple(sorted(es)))
 return tuple(sorted(out))
reps=[dict(m=[[12,15],[0,1],[2,11],[3,5],[4,6],[7,10],[8,13],[9,14]],b=b) for b in (240,241)]
perms=[]
for d in [0,2,4]:
 for f in [1,-1]:
  for g in [0,2,4,6]:
   for h in [1,-1]:
    s=[(g+h*i)%8 for i in range(7)]
    if 7 in s:continue
    for t in [0,1]:perms.append([(d+f*i)%6 for i in range(6)]+[6+i for i in s]+[13,14+t,15-t])
orb=[{sig(k,p) for p in perms} for k in reps]
assert [len(s) for s in orb]==[24,24]
assert set.union(*orb)=={sig(k,list(range(16))) for k in a['D2D12']['keys']}
idx=load('source_index.json');hash_bad=[]
for p,x in idx['sources'].items():
 try:b=z.read('sources/'+p)
 except KeyError:hash_bad.append([p,'missing']);continue
 if len(b)!=x['bytes'] or hashlib.sha256(b).hexdigest()!=x['sha256'] or hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()!=x['git_blob']:hash_bad.append([p,'hash'])
d=load('sources/results/integrated_proof_count_20261204.json');rows=load('routes.json')['rows']
assert {r['profile'].replace('×','x') for r in rows}=={r['profile'] for r in d['rows']}
nodes={n['id']:n['requires'] for n in d['nodes']};assert len(nodes)==len(d['nodes'])
def dag(nodes):
 missing=sorted({v for vs in nodes.values() for v in vs if v not in nodes})
 seen=set();stack=set();cycle=[]
 def visit(v):
  if v in stack:cycle.append(v);return
  if v in seen or v not in nodes:return
  stack.add(v)
  for u in nodes[v]:visit(u)
  stack.remove(v);seen.add(v)
 for v in nodes:visit(v)
 reachable=set()
 def reach(v):
  if v in reachable or v not in nodes:return
  reachable.add(v)
  for u in nodes[v]:reach(u)
 for r in d['rows']:reach(r['id'])
 return dict(nodes=len(nodes),reachable=len(reachable),missing=missing,cycles=cycle,unused=sorted(set(nodes)-reachable))
before=dag(nodes)
patch=['R-D1A4.direct.terminal','R-D3A6.direct.terminal']
for p in patch:nodes[p]=nodes[p]+['F01.imp']
after=dag(nodes)
assert not before['missing'] and not before['cycles'] and not after['missing'] and not after['cycles']
print(json.dumps(dict(D1D7=dict(counts=a['D1D7']['counts'],forest=144),D2D11=dict(counts=a['D2D11']['counts'],retained=168,forest=forest,phase=phase,rejected=672,metricCalls=a['D2D11']['metricCalls']),D2D12=dict(counts=a['D2D12']['counts'],orbitSizes=[len(s) for s in orb]),E13=[dict(q=x['q'],counts=x['counts'],owner=24) for x in a['E13']],graph=before,proposedEdges=[[p,'F01.imp'] for p in patch],correctedGraph=after,profiles=len(rows),flatCounts=dict(collections.Counter(r['flat'] for r in rows)),indexedSources=len(idx['sources']),sourceHashErrors=hash_bad,unresolvedPathContext=idx['unresolved_path_context'],publicationLedgerDecision=load('sources/results/completion_proof_ledger.json')['decision']),indent=2,ensure_ascii=False))
