#!/usr/bin/env python3
"""Restore the exact source inputs of the in-progress Lean4.32.2 port (NOT a proof checker).
Needs git, tar, Python >=3.9, and an already available checkout of the pinned upstream.
Writes only a fresh directory outside the checkout. No compiler is run, nothing is pushed.
"""
from pathlib import Path as P
import argparse,hashlib,json,os,shutil,subprocess,sys
if not __debug__:sys.exit('use Python without -O for fingerprint checks')
here=P(__file__).resolve().parent
ap=argparse.ArgumentParser();ap.add_argument('upstream',type=P);ap.add_argument('fresh_output',type=P);a=ap.parse_args();up=a.upstream.resolve();out=a.fresh_output.resolve();s=json.loads((here/'snapshot.json').read_text());sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
if up==out or out.is_relative_to(up) or (out.exists() and any(out.iterdir())):sys.exit('choose a fresh output directory outside the pinned checkout')
if subprocess.check_output(['git','-C',str(up),'rev-parse','HEAD'],text=True).strip()!=s['upstream']:sys.exit('wrong upstream commit')
for k,h in s['inputs'].items():
 if sha(here/k)!=h:sys.exit('resume kit hash mismatch: '+k)
src=out/'src';over=out/'overlay';dest=out/'generated';src.mkdir(parents=True);over.mkdir()
x=subprocess.Popen(['git','-C',str(up),'archive',s['upstream'],'PolygonDissection'],stdout=subprocess.PIPE)
r=subprocess.run(['tar','-x','-C',str(src)],stdin=x.stdout);x.stdout.close();t=x.wait()
if r.returncode or t:sys.exit('git archive failed')
for path,h in s['modified_inputs'].items():
 f=src/path
 if sha(f)!=h['original']:sys.exit('bad original '+path)
 tmp=over/path;tmp.parent.mkdir(exist_ok=True,parents=True);shutil.copyfile(f,tmp)
subprocess.run(['git','apply',str(here/'port-in-progress.patch')],cwd=over,env={**os.environ,'GIT_CEILING_DIRECTORIES':str(out)},check=True)
for k,v in s['modified_inputs'].items():
 if sha(over/k)!=v['ported']:sys.exit('bad restored overlay '+k)
subprocess.run([sys.executable,str(here/'compose.py'),'--source',str(src),'--overlay',str(over),'--out',str(dest)],check=True)
manifest=json.loads((dest/'chunks.json').read_text())
if sha(dest/'chunks.json')!=s['full_line_and_hash_map']:sys.exit('source/bundle manifest mismatch')
for m,h in s['expected_bundles'].items():
 if sha((dest/P(*m.split('.'))).with_suffix('.lean'))!=h:sys.exit('bad reconstructed bundle '+m)
# This patch preserves all source spans in the frozen line map.
subprocess.run(['git','apply',str(here/'lean432-fixes.patch')],cwd=dest,
               env={**os.environ,'GIT_CEILING_DIRECTORIES':str(out)},check=True)
for name,expected in s['corrected_bundles'].items():
 f=(dest/P(*name.split('.'))).with_suffix('.lean')
 if sha(f)!=expected:sys.exit('bad corrected bundle '+name)
print('Reconstructed',len(s['expected_bundles']),'candidate bundles with',len(s['corrected_bundles']),'corrections. NO theorem was checked.')
