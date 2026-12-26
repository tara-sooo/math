#!/usr/bin/env python3
"""Compile the reconstructed candidate source port serially under the pinned PROJECT's `lake env`.
Source reconstruction is not a proof. This script reports a final theorem only after both public
terminal names re-import successfully with only propext/Classical.choice/Quot.sound.
Supply a fresh WORK initially, or the same work directory after an interruption. No networking.
Usage: lake env python3 continue-port.py PROJECT RESTORED WORK [--through 2]
"""
from pathlib import Path as P
import argparse,hashlib,json,os,re,shutil,subprocess,sys
if not __debug__:sys.exit('use Python without -O for fingerprint checks')
here=P(__file__).resolve().parent;ap=argparse.ArgumentParser();ap.add_argument('project',type=P);ap.add_argument('restored',type=P);ap.add_argument('work',type=P);ap.add_argument('--through',type=int,default=12);ap.add_argument('--sources-only',action='store_true');a=ap.parse_args();proj=a.project.resolve();rst=a.restored.resolve();work=a.work.resolve();src=rst/'src';over=rst/'overlay';gen=rst/'generated';sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest();mf=gen/'chunks.json';frozen=json.loads((here/'snapshot.json').read_text());assert sha(mf)==frozen['full_line_and_hash_map'];cg=json.loads(mf.read_text());assert len(cg['chunks'])==13 and 0<=a.through<=12
lean=shutil.which(os.environ.get('LEAN','lean'));assert lean and 'version 4.32.2' in subprocess.check_output([lean,'--version'],text=True);lean=str(P(lean).resolve());m=json.loads((proj/'lake-manifest.json').read_text());assert {p.get('rev') for p in m['packages'] if p.get('name')=='mathlib'}=={'905b95818eb32af7874a58b427f50c1711a5e96c'}
def rel(n):return P(*n.split('.')).with_suffix('.lean')
jobs=[]
for n in cg['standalone_modules']:
 p=rel(n);base=over if (over/p).is_file() else src;assert sha(base/p)==frozen['modified_inputs'][str(p)]['ported'];jobs.append((n,base,base/p))
for c in cg['chunks']:
 n=c['name'];p=gen/rel(n)
 assert frozen['expected_bundles'][n]==c['sha256']
 assert sha(p)==frozen['corrected_bundles'].get(n,c['sha256'])
 jobs.append((n,gen,p))
if a.sources_only:print('Verified pinned source fingerprints only; NO theorem checked.');sys.exit(0)
if any(work==p or work.is_relative_to(p) for p in [proj,rst]):sys.exit('Choose a working output outside the project and the restored snapshot')
obj=work/'olean';log=work/'logs';cache=work/'receipts';obj.mkdir(exist_ok=True,parents=True);log.mkdir(exist_ok=True);cache.mkdir(exist_ok=True);paths=[str(P(p or '.').resolve()) for p in os.environ.get('LEAN_PATH','').split(os.pathsep)];env={**os.environ,'LEAN_PATH':os.pathsep.join([str(obj)]+paths),'LEAN_NUM_THREADS':'1'};seen={};allowed={'propext','Classical.choice','Quot.sound'}
for n,base,f in jobs[:len(cg['standalone_modules'])+a.through+1]:
 o=(obj/rel(n)).with_suffix('.olean');o.parent.mkdir(exist_ok=True,parents=True);r=cache/(n+'.json');key=dict(source=sha(f),prior_outputs=dict(seen));prior=json.loads(r.read_text()) if r.exists() else {};ok=prior.get('key')==key and o.is_file() and sha(o)==prior.get('output')
 if not ok:
  with (log/(n+'.log')).open('w') as h:p=subprocess.run([lean,'-E','hasSorry','-M4096','-j1','-s','65536','-DwarningAsError=false','-R',str(base),'-o',str(o),str(f)],env=env,cwd=base,stdout=h,stderr=subprocess.STDOUT)
  tx=(log/(n+'.log')).read_text(errors='replace');
  if p.returncode or 'sorryAx' in tx or re.search(r"declaration uses ['`]sorry['`]",tx):sys.exit('Rejected '+n+'; see '+str(log))
  prior={'key':key,'output':sha(o)};r.write_text(json.dumps(prior,indent=2)+'\n')
 seen[n]=prior['output'];print('reused' if ok else 'checked',n,flush=True)
if a.through<12:print('Partial source port; final E not checked.');sys.exit(0)
names=['PolygonDissection.Research.RowGraph.RegularHull.no_three','PolygonDissection.Research.RowGraph.RegularHull.no_three_of_preconnected'];audit=work/'EFinalScope.lean';audit.write_text('import '+cg['chunks'][-1]['name']+'\n'+''.join('#print axioms '+n+'\n' for n in names));r=subprocess.run([lean,'-E','hasSorry','-M4096','-j1','-R',str(work),str(audit)],env=env,cwd=work,text=True,stdout=subprocess.PIPE,stderr=subprocess.STDOUT);(log/'E-final.txt').write_text(r.stdout);print(r.stdout,end='');
if r.returncode:sys.exit('Final import failed')
for n in names:
 z=re.search("'"+re.escape(n)+r"' depends on axioms:\s*\[([^\]]*)\]",r.stdout,re.S)
 if not z or {s.strip() for s in z[1].split(',') if s.strip()}-allowed:sys.exit('Missing or nonstandard axioms: '+n)
print('Polygonal E verified for both interfaces. This does not prove the separate curved-piece reduction.')
