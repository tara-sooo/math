#!/usr/bin/env python3
"""Replay precisely selected ported modules; no upstream checkout is modified.
Run under `lake env` of the pinned 4.32.2 Jordan project so LEAN_PATH includes Mathlib.
The full theorem is not implied by the default checkpoint or all-green leaf modules.
"""
import argparse, hashlib, json, os, pathlib, re, shutil, subprocess, sys
P=pathlib.Path
HERE=P(__file__).resolve().parent
SHA='757b4a18eea87584707afe09edc34cd3d36325cd'
LEAVES=['PolygonDissection.CornerSlots','PolygonDissection.DirectedAngle','PolygonDissection.FiniteClosedCover','PolygonDissection.FiniteCycleOrder','PolygonDissection.GeometricSubdivision','PolygonDissection.LeafPairTransport','PolygonDissection.LocalCyclicOrder','PolygonDissection.OrientedArea','PolygonDissection.ProblemStatement','PolygonDissection.CellAngleAccounting']
ap=argparse.ArgumentParser();ap.add_argument('--prepare-only',action='store_true',help='verify and apply the source patches only; no proof is checked');ap.add_argument('upstream',type=P,help='clean git clone, at the pinned HEAD');ap.add_argument('build',type=P,help='fresh empty output directory; never use upstream');ap.add_argument('--root',action='append',help='instead of checkpoint list, try this exact root (may fail until port is complete)');args=ap.parse_args();up=args.upstream.resolve();out=args.build.resolve();
if out==up or out.is_relative_to(up):sys.exit('output must be outside the pinned checkout')
if subprocess.check_output(['git','rev-parse','HEAD'],cwd=up,text=True).strip()!=SHA:sys.exit('wrong source commit')
found=shutil.which(os.environ.get('LEAN','lean'))
if not found:sys.exit('Lean executable not found; invoke this under lake env')
lean=str(P(found).resolve())
if 'version 4.32.2' not in subprocess.check_output([lean,'--version'],text=True):sys.exit('wrong target Lean')
if out.exists() and any(out.iterdir()):sys.exit('output must be empty: refusing to trust stale oleans')
out.mkdir(parents=True,exist_ok=True);src=out/'src';obj=out/'olean';logs=out/'logs';obj.mkdir();logs.mkdir();src.mkdir()
snapshot=subprocess.Popen(['git','archive',SHA,'PolygonDissection'],cwd=up,stdout=subprocess.PIPE);subprocess.run(['tar','-x','-C',str(src)],stdin=snapshot.stdout,check=True);snapshot.stdout.close()
if snapshot.wait()!=0:sys.exit('git archive failed')
with open(HERE/'patch-sources.json') as f:checks=json.load(f)
for p,h in checks.items():
 if hashlib.sha256((src/p).read_bytes()).hexdigest()!=h['upstream']:sys.exit('wrong original SHA256: '+p)
subprocess.run(['git','apply',str(HERE/'lean4.32.patch')],cwd=src,env={**os.environ,'GIT_CEILING_DIRECTORIES':str(src.parent)},check=True)
for p,h in checks.items():
 if hashlib.sha256((src/p).read_bytes()).hexdigest()!=h['patched']:sys.exit('wrong patched SHA256: '+p)
if args.prepare_only:
 print('source prepared and patches hash-checked; NO proof was checked');sys.exit(0)
paths=[str(P(d or '.').resolve()) for d in os.environ.get('LEAN_PATH','').split(os.pathsep)]
env={**os.environ,'LEAN_PATH':os.pathsep.join([str(obj)]+paths),'LEAN_NUM_THREADS':'1'};done=set()
def module(m):
 if m in done:return
 p=P(*m.split('.')).with_suffix('.lean');code=(src/p).read_text()
 for n in re.findall(r'(?m)^\s*(?:public\s+)?import\s+(PolygonDissection\S*)\s*$',code):module(n)
 o=(obj/p).with_suffix('.olean');o.parent.mkdir(exist_ok=True,parents=True)
 with open(logs/(m+'.log'),'w') as log:proc=subprocess.run([lean,'-E','hasSorry','-j1','-s','65536','-R',str(src),'-o',str(o),str(src/p)],cwd=src,env=env,stdout=log,stderr=subprocess.STDOUT)
 if proc.returncode:sys.exit('failed: '+m+' (see '+str(logs/(m+'.log'))+')')
 done.add(m);print('ok',m,flush=True)
for m in args.root or LEAVES:module(m)
print('checked source modules:',len(done));print('selected roots:', ', '.join(args.root or LEAVES))

checks_by_module={
 'PolygonDissection.FiniteCycleOrder':['PolygonDissection.FiniteCycleOrder.numbering'],
 'PolygonDissection.GeometricSubdivision':['PolygonDissection.GeometricSubdivision.affine_parameter'],
 'PolygonDissection.LeafPairTransport':['PolygonDissection.LeafPairTransport.reach_symmetric'],
 'PolygonDissection.Research.RegularDissection':['PolygonDissection.Research.RowGraph.RegularHull.no_three'],
 'PolygonDissection.Research.InteriorDissection':['PolygonDissection.Research.RowGraph.RegularHull.no_three_of_preconnected']}
selected={m:v for m,v in checks_by_module.items() if m in done}
if selected:
 audit=out/'PortAxiomAudit.lean';names=sum(selected.values(),[])
 audit.write_text(''.join('import '+m+'\n' for m in sorted(selected))+''.join('#print axioms '+n+'\n' for n in names))
 run=subprocess.run([lean,'-E','hasSorry','-j1','-R',str(out),str(audit)],cwd=out,env=env,text=True,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
 (logs/'axioms.txt').write_text(run.stdout);print(run.stdout,end='')
 if run.returncode:sys.exit('axiom audit failed to compile')
 allowed={'propext','Classical.choice','Quot.sound'}
 for n in names:
  if "'"+n+"' does not depend on any axioms" in run.stdout:continue
  z=re.search("'"+re.escape(n)+r"' depends on axioms:\s*\[([^\]]*)\]",run.stdout,re.S)
  if not z:sys.exit('missing axiom result: '+n)
  bad={x.strip() for x in z[1].split(',') if x.strip()} - allowed
  if bad:sys.exit('nonstandard axioms in '+n+': '+str(sorted(bad)))
