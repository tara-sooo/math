"""Check 32 compact normal signatures; compare extraction to geometric survivors."""
import json
from collections import Counter
from pathlib import Path
from normals5 import endpoint_dets
from verify5 import origins

G=list(origins());counts=Counter()
for l in Path('geometry5.log').read_text().splitlines():
    if not l.startswith('survive '):continue
    z=l.split();i,m=map(int,z[1:3]);slots=list(map(int,z[4:14]));p=list(map(int,z[15:27]));vs,paths=endpoint_dets(G[i],slots,m,p)
    counts[tuple(sorted((vs[i][3],vs[j][3],d) for i,j,d in paths))]+=1
records=[{'multiplicity':v,'paths':[list(t) for t in k]} for k,v in sorted(counts.items())]
assert records==json.loads(Path('normal_signatures.json').read_text())
assert len(records)==32 and sum(counts.values())==84
stats=Counter()
for k,v in sorted(counts.items()):
    cross=[(i,j,d) for i,j,d in k if i<3<=j];assert cross
    i,j,d0=cross[0];n0=(4*i-3)%12
    n=lambda r:(4*r-3)%12 if r<3 else (n0+d0*3*(r-j))%12
    assert any(d<0 for x,y,d in k if not x<3<=y)
    assert len({d for x,y,d in cross})==2
    bad=False;ax=set()
    for x,y,d in k:
        c=x<3<=y;eps=d*d0 if c else d;target=(n(y)+(0 if c else 6))%12
        if eps==1:bad |= n(x)!=target
        else:ax.add((n(x)+target)%12)
    if bad:stats['preserving_mismatch']+=v
    else:
        assert len(ax)>1 or not ax.issubset({0,4,8})
        stats['reflection_mismatch']+=v
assert stats=={'preserving_mismatch':76,'reflection_mismatch':8}
print('32 signatures, 84 records:',dict(stats))
