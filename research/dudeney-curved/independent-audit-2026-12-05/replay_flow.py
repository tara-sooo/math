#!/usr/bin/env python3
"""Replay R3 with a different exact metric decision procedure; no palette pruning.
Usage: python3 replay_flow.py PATH_TO_PINNED_ROUND_03 [--nosym]
Requires Python3 and g++ (C++17). Uses temporary files only.
"""
import argparse, hashlib, subprocess, tempfile
from pathlib import Path
p=argparse.ArgumentParser();p.add_argument('round3',type=Path);p.add_argument('--nosym',action='store_true');args=p.parse_args()
root=args.round3.resolve()
expected={'gen.py':'7bd647fa3684d1b16e5b546362ec3af0bd798c4599269d5c00c9f7098830b42c','check.cpp':'2679bfa2c05eac8561322cf004e2056a2d8bdeecb2443da7c9f87a878b258bf1'}
for f,sha in expected.items():
    assert hashlib.sha256((root/f).read_bytes()).hexdigest()==sha, f
src=(root/'check.cpp').read_text()
inc=Path(__file__).with_name('flow_metric.inc').read_text()
assert src.count('struct Model{')==1
src=src.replace('struct Model{',inc+'\nstruct Model{')
# Remove the ternary dual preparation and metric loop completely.
a=src.index(' int num=1;');b=src.index('\n }\n bool metric()',a)
src=src[:a]+src[b:]
a=src.index('   // Quick one-coordinate certificate');b=src.index('\n }\n bool palette',a)
src=src[:a]+'''   bool feasible=flowMetric(r,cols);memo.emplace(key,feasible);return feasible;'''+src[b:]
old='if(!possiblePalette(z,rem))return false;'
assert src.count(old)==1
src=src.replace(old,'// independent replay: palette pruning disabled')
gen=(root/'gen.py').read_text()
if args.nosym:
    old='if w!=min([w[i:]+w[:i] for i in range(n)]+[refl[i:]+refl[:i] for i in range(n)]):return'
    assert gen.count(old)==1
    gen=gen.replace(old,'if False:return')
with tempfile.TemporaryDirectory() as d:
    d=Path(d);(d/'gen.py').write_text(gen);(d/'check.cpp').write_text(src)
    with (d/'models.txt').open('wb') as out:subprocess.run(['python3',str(d/'gen.py')],stdout=out,check=True)
    if not args.nosym:assert hashlib.sha256((d/'models.txt').read_bytes()).hexdigest()=='3eabaa844fee7c50c7fb4a1a39c558b07a3ca20aaceca59ac82fb0fffe729928'
    subprocess.run(['g++','-O3','-std=c++17',str(d/'check.cpp'),'-o',str(d/'check')],check=True)
    with (d/'models.txt').open('rb') as inp:out=subprocess.check_output([str(d/'check'),'2'],stdin=inp,text=True)
    print(out,end='')
    expected_counts=[(40,1136,4444,2560),(126,13193,95157,57208),(128,129892,2682794,1569180)]
    if not args.nosym:
        expected_out=''.join(f'pass {i} models {m} covers {c} complete missing-event pairings {p} palette-ok {t} survivors 0\n' for i,(m,c,p,t) in enumerate(expected_counts))
        assert out==expected_out
    else:
        lines=out.splitlines();assert len(lines)==3
        for i,(m,c,t) in enumerate([(496,9120,16848),(942,74064,341712),(312,325944,3884664)]):
            s=lines[i].split();assert s[:6]==['pass',str(i),'models',str(m),'covers',str(c)] and s[-4:]==['palette-ok',str(t),'survivors','0']
