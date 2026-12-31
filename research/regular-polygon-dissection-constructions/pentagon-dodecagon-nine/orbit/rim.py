from pack import *
import sys
def emit(filename):
    g=set(line.split()[0] for line in open(filename))
    for tag,u,v,maps in instances():
        if tag not in g:continue
        print(tag)
        for ps in (u,v):
            n,zs=boundary(*arrangement(ps),[1,2,5,7,8,9])
            out=dict(zs)
            p=zs[0][0];a=[]
            while p in out:
                a.append(p);p=out.pop(p)
            assert n==1 and not out and len(a)==len(zs) and twice(tuple(a))>0
            print(len(a),*(enc(c) for z in a for c in z))
if __name__=='__main__':emit(sys.argv[1])
