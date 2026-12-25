#!/usr/bin/env python3
"""Topologically replay this package's Lean sources using already-pinned dependency oleans.

Usual end-user entry point: lake build RegularJordanCheckpoint.  This auxiliary
runner is useful on a small offline computer that already verified the pinned
mathlib/Schoenflies/curved-dudeney packages. It never runs Lake updates or
network requests. New project sources are rebuilt; do not put previous
project outputs in --dependencies. The printed source scan complements (and
never substitutes for) Lean kernel checks.
"""
import argparse, hashlib, json, os, pathlib, re, subprocess, sys, time

def strip_lean(s):
    out=[]; i=0; depth=0; quote=False
    while i<len(s):
        if depth:
            if s.startswith('/-',i): depth+=1; i+=2
            elif s.startswith('-/',i): depth-=1; i+=2
            else: out.append('\n' if s[i]=='\n' else ' '); i+=1
        elif quote:
            if s[i]=='\\': i+=2
            elif s[i]=='"': quote=False; i+=1
            else: out.append('\n' if s[i]=='\n' else ' '); i+=1
        elif s.startswith('--',i):
            e=s.find('\n',i); i=len(s) if e<0 else e
        elif s.startswith('/-',i): out.append(' '); depth=1; i+=2
        elif s[i]=='"': out.append(' '); quote=True; i+=1
        else: out.append(s[i]); i+=1
    return ''.join(out)

def main():
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--project',type=pathlib.Path,default=pathlib.Path(__file__).resolve().parent.parent)
    ap.add_argument('--build-dir',type=pathlib.Path,default=None)
    ap.add_argument('--lean',default='lean')
    ap.add_argument('--dependencies',default=os.environ.get('LEAN_PATH',''))
    ap.add_argument('--list-only',action='store_true')
    ap.add_argument('--all',action='store_true',help='include every committed source under live package namespaces')
    ap.add_argument('targets',nargs='*')
    args=ap.parse_args(); root=args.project.resolve()
    build=(args.build_dir or root/'.lake'/'checkpoint-replay').resolve()
    namespaces={'RegularJordan','RegularJordanCheckpoint','CurvedJ3','audit','PolygonDissection','PortedPolygonal','JordanDissection','Physical','PhysicalEdges'}
    fs={'.'.join(p.relative_to(root).with_suffix('').parts):p for p in root.glob('**/*.lean')
        if p.relative_to(root).parts[0].split('.')[0] in namespaces}
    imports={}; hashes={}
    for m,p in fs.items():
        s=p.read_bytes(); scan=strip_lean(s.decode()); hashes[m]=hashlib.sha256(s).hexdigest()
        bad=re.search(r'\b(sorry|sorryAx|admit|native_decide)\b|^\s*(?:(?:private|protected|noncomputable)\s+)*(?:axiom|constant)\b',scan,re.M)
        if bad: raise ValueError(f'{m}: forbidden declaration/tactic at stripped source line {scan[:bad.start()].count(chr(10))+1}')
        names=[imp for line in scan.splitlines() for imp in re.findall(r'^\s*(?:(?:public|private|meta|all)\s+)*import\s+([A-Za-z0-9_.]+)',line)]
        missing=[n for n in names if n.split('.')[0] in namespaces and n not in fs]
        if missing: raise ValueError(f'{m}: missing local imports {missing}')
        imports[m]=[n for n in names if n in fs]
    todo=sorted(fs) if args.all else args.targets or ['RegularJordanCheckpoint']
    visiting=set(); seen=set(); order=[]
    def visit(m):
        if m not in fs: raise ValueError(f'unknown project target {m}')
        if m in visiting: raise ValueError(f'cycle while visiting {m}')
        if m in seen: return
        visiting.add(m)
        for n in imports[m]: visit(n)
        visiting.remove(m); seen.add(m); order.append(m)
    for m in todo: visit(m)
    print(f'Local sources in package: {len(fs)}; reachable from selected targets: {len(order)}',flush=True)
    if args.list_only:
        for m in order: print(m,hashes[m])
        return
    version=subprocess.check_output([args.lean,'--version'],text=True).strip()
    if not re.search(r'\b4\.32\.2\b',version): raise ValueError('expected Lean 4.32.2: '+version)
    build.mkdir(parents=True,exist_ok=True)
    env=dict(os.environ)
    env['LEAN_PATH']=str(build)+(os.pathsep+args.dependencies if args.dependencies else '')
    report={'lean':version,'targets':todo,'completed':[]}
    for m in order:
        rel=fs[m].relative_to(root)
        out=build/rel.with_suffix('.olean'); out.parent.mkdir(parents=True,exist_ok=True)
        log=build/rel.with_suffix('.log')
        vendor=m.startswith(('PolygonDissection.','PortedPolygonal.'))
        cmd=[args.lean,'-j1','-E','hasSorry','-DwarningAsError='+('false' if vendor else 'true'),'-o',str(out),str(rel)]
        print('checking',m,flush=True); t=time.monotonic()
        with log.open('w') as h: proc=subprocess.run(cmd,cwd=root,env=env,stdout=h,stderr=subprocess.STDOUT)
        if proc.returncode:
            print(log.read_text(),file=sys.stderr)
            raise SystemExit(proc.returncode)
        printed=re.findall(r'depends on axioms:\s*\[([^\]]*)\]',log.read_text())
        forbidden=sorted({a.strip() for values in printed for a in values.split(',') if a.strip()}-{'propext','Quot.sound','Classical.choice'})
        if forbidden: raise ValueError(f'{m}: unexpected axioms {forbidden}')
        report['completed'].append({'module':m,'source_sha256':hashes[m],'seconds':round(time.monotonic()-t,2),'printed_axioms':printed})
        (build/'replay.json').write_text(json.dumps(report,indent=2)+'\n')
    print('Completed all requested targets on the verified dependency cache.',flush=True)
if __name__=='__main__': main()
