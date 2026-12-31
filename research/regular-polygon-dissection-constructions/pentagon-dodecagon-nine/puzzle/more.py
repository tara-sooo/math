from pathlib import Path
import sys,itertools
sys.path.insert(0,str(Path(__file__).resolve().parent.parent))
from draw import *
from collections import Counter
mx=int(sys.argv[1])
cases=[]
def line(p):
    if area(p)<0:p=p[::-1]
    return str(len(p))+' '+' '.join(f'{z.real:.17g} {z.imag:.17g}' for z in p)

for family,(period,rows) in enumerate(g.all_strips()):
 for i,row in enumerate(rows):
  for tilt in [-1,1]:
    p,w,l,c=map(val,g.frame(period,tilt))
    tr=complex(c,l)
    reds=[[complex(val(x),val(y)) for x,y in vertices] for _,vertices in g.red_tiles()]
    blues=[[tr*complex(val(g.measured(u)),val(g.measured(v))).conjugate() for u,v in t.points] for t in row]
    ds=list(g.pairs(period,row,tilt))
    samples=sorted(set(round(float(t),12) for a,b,t in g.sweep(ds) if a<=mx and t<1))
    for j,tau in enumerate(samples):
        polys=[]
        for (name,sign,ix,label,m),_,outer in ds:
            if outer[0]-1e-10>tau or outer[1]+1e-10<tau:continue
            idx=(ix+1)*4+(sign==-1)*2+(name=='C')
            blu=blues[next(n for n,z in enumerate(row) if z.label==label)]
            piece=clip(reds[idx],[v+tr*p*(m+tau) for v in blu])
            if abs(area(piece))>=1e-10:polys.append(piece)
        assert abs(sum(abs(area(z)) for z in polys)-3)<1e-8,(family,i,tilt,tau,len(polys),sum(abs(area(z)) for z in polys))
        if len(polys)>mx:continue
        ix=family*100+i*2+(tilt==1)
        cases.append((len(polys),ix,j,tau,polys))
print(Counter(t[0] for t in cases),file=sys.stderr)
for n,ix,j,tau,ps in sorted(cases):
 print(ix,j,n)
 print(line(S))
 print(line(D))
 for z in ps:print(line(z))
 print(ix,j,n,tau,file=sys.stderr)

