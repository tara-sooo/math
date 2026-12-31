import sys
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/"recut"))
from geometry import *

def write(p):
    print(len(p),' '.join(f'{float(a):.17g} {float(b):.17g}' for a,b in p))

for i,keys in CASES.items():
    for j,key in enumerate(keys):
        data=cells(i,phase(i,key))
        for variant,(back,flip,side) in enumerate([(0,0,0),(0,1,0),(0,0,1),(1,0,1)]):
            ps=variants(data,back,flip)[side]
            print(i+variant*10,j,len(data))
            write(pent)
            write(D)
            for p0 in ps:write(p0)
