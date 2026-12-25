#!/usr/bin/env python3
"""Replay precisely selected ported modules; no upstream checkout is modified.
Run under `lake env` of the pinned 4.32.2 Jordan project so LEAN_PATH includes Mathlib.
The full theorem is not implied by the default checkpoint or all-green leaf modules.
"""
import argparse, difflib, hashlib, json, os, pathlib, re, subprocess, sys
P=pathlib.Path
HERE=P(__file__).resolve().parent
SHA='757b4a18eea87584707afe09edc34cd3d36325cd'
LEAVES=['PolygonDissection.CornerSlots','PolygonDissection.DirectedAngle','PolygonDissection.FiniteClosedCover','PolygonDissection.FiniteCycleOrder','PolygonDissection.GeometricSubdivision','PolygonDissection.LeafPairTransport','PolygonDissection.LocalCyclicOrder','PolygonDissection.OrientedArea','PolygonDissection.ProblemStatement','PolygonDissection.CellAngleAccounting']
ap=argparse.ArgumentParser();ap.add_argument('upstream',type=P,help='clean git clone, at the pinned HEAD');ap.add_argument('build',type=P,help='fresh empty output directory; never use upstream');ap.add_argument('--root',action='append',help='instead of checkpoint list, try this exact root (may fail until port is complete)');args=ap.parse_args();up=args.upstream.resolve();out=args.build.resolve();assert out!=up and not out.is_relative_to(up)
assert subprocess.check_output(['git','rev-parse','HEAD'],cwd=up,text=True).strip()==SHA,'wrong source commit'
assert 'version 4.32.2' in subprocess.check_output([os.environ.get('LEAN','lean'),'--version'],text=True),'wrong target Lean'
if out.exists() and any(out.iterdir()):sys.exit('output must be empty: refusing to trust stale oleans')
out.mkdir(parents=True,exist_ok=True);src=out/'src';obj=out/'olean';logs=out/'logs';obj.mkdir();logs.mkdir();src.mkdir()
snapshot=subprocess.Popen(['git','archive',SHA,'PolygonDissection'],cwd=up,stdout=subprocess.PIPE);subprocess.run(['tar','-x','-C',str(src)],stdin=snapshot.stdout,check=True);snapshot.stdout.close();assert snapshot.wait()==0
with open(HERE/'patch-sources.json') as f:checks=json.load(f)
for p,h in checks.items():assert hashlib.sha256((src/p).read_bytes()).hexdigest()==h['upstream'],p
subprocess.run(['git','apply',str(HERE/'lean4.32.patch')],cwd=src,env={**os.environ,'GIT_CEILING_DIRECTORIES':str(src.parent)},check=True)
for p,h in checks.items():assert hashlib.sha256((src/p).read_bytes()).hexdigest()==h['patched'],p
env={**os.environ,'LEAN_PATH':str(obj)+os.pathsep+os.environ.get('LEAN_PATH',''),'LEAN_NUM_THREADS':'1'};done=set()
def module(m):
 if m in done:return
 p=P(*m.split('.')).with_suffix('.lean');code=(src/p).read_text()
 for n in re.findall(r'(?m)^\s*(?:public\s+)?import\s+(PolygonDissection\S*)\s*$',code):module(n)
 o=(obj/p).with_suffix('.olean');o.parent.mkdir(exist_ok=True,parents=True)
 with open(logs/(m+'.log'),'w') as log:proc=subprocess.run([os.environ.get('LEAN','lean'),'-j1','-s','65536','-R',str(src),'-o',str(o),str(src/p)],cwd=src,env=env,stdout=log,stderr=subprocess.STDOUT)
 if proc.returncode:sys.exit('failed: '+m+' (see '+str(logs/(m+'.log'))+')')
 done.add(m);print('ok',m,flush=True)
for m in args.root or LEAVES:module(m)
print('checked source modules:',len(done));print('selected roots:', ', '.join(args.root or LEAVES))
