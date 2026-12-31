import sys,json
from pathlib import Path
base=Path(__file__).resolve().parent
sys.path.insert(0,str(base.parent.parent/'recut'));import field as F
def k(d):return F.K(d[0],tuple(map(tuple,d[1])))
data=json.load(open(base/'axis-exchange-exact.json'));p=int(sys.argv[1])if len(sys.argv)>1 else 60601;x=next(F.embeddings(p));print(p);print('AXSWAP-closed-997 1 1')
for vs in data['residual_halves']:
 v=[tuple(k(d).mod(p,x)for d in w)for w in vs];print(len(v),*(s for sides in zip(v,v[1:]+v[:1]) for z in sides for s in z))
