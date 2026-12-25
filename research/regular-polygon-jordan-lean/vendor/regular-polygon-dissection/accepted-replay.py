#!/usr/bin/env python3
"""Replay only genuinely accepted source bundles and their exact public checks, from a fresh output.
Invoke under `lake env` of the pinned target: python3 .../accepted-replay.py PROJECT NEW_OUTPUT.
This works without the laboratory's cached `.olean` imports for any PolygonDissection source.
Those original Mathlib 4.32.2 dependencies must, as usual, be available on LEAN_PATH.
"""
import argparse,hashlib,json,os,pathlib,re,shutil,subprocess,sys
P=pathlib.Path;me=P(__file__).resolve().parent
ap=argparse.ArgumentParser();ap.add_argument('project',type=P);ap.add_argument('output',type=P);a=ap.parse_args();root=a.project.resolve();out=a.output.resolve();spec=json.loads((me/'accepted-manifest.json').read_text());lean=shutil.which(os.environ.get('LEAN','lean'))
if not lean or 'version 4.32.2' not in subprocess.check_output([lean,'--version'],text=True):sys.exit('pinned Lean 4.32.2 required')
if out==root or out.is_relative_to(root) or (out.exists() and any(out.iterdir())):sys.exit('output must be fresh and outside project')
out.mkdir(parents=True,exist_ok=True);obj=out/'olean';obj.mkdir();logs=out/'logs';logs.mkdir();env={**os.environ,'LEAN_PATH':os.pathsep.join([str(obj)]+[str(P(p or '.').resolve()) for p in os.environ.get('LEAN_PATH','').split(os.pathsep)]),'LEAN_NUM_THREADS':'1'}
for row in spec['accepted_modules']:
 module=row['module'];rel=P(*module.split('.'));src=(root/rel).with_suffix('.lean');p=(obj/rel).with_suffix('.olean');p.parent.mkdir(parents=True,exist_ok=True)
 if hashlib.sha256(src.read_bytes()).hexdigest()!=row['sha256']:sys.exit('source hash mismatch '+str(src))
 with (logs/(module+'.log')).open('w') as log:
  r=subprocess.run([lean,'-j1','-s','65536','-DwarningAsError=false','-R',str(root),'-o',str(p),str(src)],cwd=root,env=env,stdout=log,stderr=subprocess.STDOUT)
 content=(logs/(module+'.log')).read_text(errors='replace')
 if r.returncode or 'sorryAx' in content or "declaration uses 'sorry'" in content:sys.exit('module rejected: '+module+'; see '+str(logs))
 print('checked',module,flush=True)
cert=out/'AcceptedAudit.lean';cert.write_text(''.join('import '+x+'\n' for x in spec['audit_imports'])+''.join('#print axioms '+x+'\n' for x in spec['verified_declarations']));r=subprocess.run([lean,'-j1','-R',str(out),str(cert)],env=env,cwd=out,text=True,stdout=subprocess.PIPE,stderr=subprocess.STDOUT);(logs/'axioms.txt').write_text(r.stdout);print(r.stdout,end='')
if r.returncode:sys.exit('axiom audit failed')
for n in spec['verified_declarations']:
 if "'"+n+"' does not depend on any axioms" in r.stdout:continue
 m=re.search("'"+re.escape(n)+r"' depends on axioms:\s*\[([^\]]*)\]",r.stdout,re.S)
 if not m or {s.strip() for s in m[1].split(',') if s.strip()}-{'propext','Classical.choice','Quot.sound'}:sys.exit('unknown or unacceptable axiom set: '+n)
print('All listed modules and listed declaration checks passed.')
if not spec.get('actual_terminal_checked'):print('CHECKPOINT ONLY: the target theorem E is not in this accepted set.')
