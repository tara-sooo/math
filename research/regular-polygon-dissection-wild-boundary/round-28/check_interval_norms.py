#!/usr/bin/env python3
"""Outward integer shape and mask geometry, without algebraic Fraction operations.
Raw range: python check_interval_norms.py LO HI [--vertex]
Filtered:  python check_interval_norms.py --manifest file.jsonl [--vertex]
All comparisons, vertices, affine intercepts and slopes are exact enclosures.
"""
import argparse
from concurrent.futures import ProcessPoolExecutor,as_completed
from math import isqrt
from pathlib import Path
import subprocess
import tempfile
import json

P=1<<44
Q=1<<20
F=P//Q

def cdiv(x,y):return -((-x)//y)
def z(i):return i*P,i*P
def add(a,b):return a[0]+b[0],a[1]+b[1]
def sub(a,b):return a[0]-b[1],a[1]-b[0]
def neg(a):return -a[1],-a[0]
def mul(a,b):
    t=(a[0]*b[0],a[0]*b[1],a[1]*b[0],a[1]*b[1])
    return min(t)//P,cdiv(max(t),P)
def scale(a,n):
    return (a[0]*n,a[1]*n) if n>=0 else (a[1]*n,a[0]*n)
def rat(a,n,d):
    u,v=scale(a,n)
    assert d>0
    return u//d,cdiv(v,d)
def div(a,b):
    if b[1]<0:return div(neg(a),neg(b))
    assert b[0]>0,(a,b)
    lo=a[0]*P//(b[0] if a[0]<0 else b[1])
    hi=cdiv(a[1]*P,b[0] if a[1]>0 else b[1])
    return lo,hi
def ab(a):
    return (max(a[0],-a[1],0),max(-a[0],a[1]))
def min2(a,b):return min(a[0],b[0]),min(a[1],b[1])
def max2(a,b):return max(a[0],b[0]),max(a[1],b[1])
def lo(a):return a[0]//F
def hi(a):return cdiv(a[1],F)
def root(a):
    assert a[0]>=0
    return isqrt(a[0]*P),isqrt(a[1]*P)+1

ROOT3=root(z(3))

class Shape:
    def __init__(self,j,y,k):
        D=j*j+3*y*y
        assert D>9 and j>3*abs(y) and (j-y)%2==0 and 0<12*k**4<D*D
        self.k=z(k)
        self.A=rat(ROOT3,D,6)
        self.U=U=root(sub(self.A,z(k*k)))
        assert U[0]>0
        K=self.k
        tt=add(U,K);dd=sub(U,K)
        self.T=[(neg(rat(dd,1,2)),neg(rat(tt,1,2))),
                (rat(tt,1,2),neg(rat(dd,1,2))),
                (rat(dd,1,2),rat(tt,1,2)),
                (neg(rat(tt,1,2)),rat(dd,1,2))]
        X=rat(z(j),1,3)
        x=rat(ROOT3,y,3);b=X
        self.V=[]
        for _ in range(6):
            self.V.append((x,b))
            x,b=rat(sub(x,mul(ROOT3,b)),1,2),rat(add(mul(ROOT3,x),b),1,2)
        normals=[]
        for (a,b),(x,y1) in zip(self.V,self.V[1:]+self.V[:1]):
            nx=sub(y1,b);ny=sub(a,x)
            assert nx[0]>0 or nx[1]<0
            slope=div(ny,nx)
            normals.append((nx[0]>0,slope,add(a,mul(slope,b))))
        self.normals=normals
        self.square_slopes=neg(div(K,U)),div(U,K)
        wedge=rat(self.A,1,2)
        self.wedge_parts=div(wedge,U),div(wedge,K)

        p=max2(K,U);q=min2(K,U);H=rat(add(p,q),1,2)
        u=rat(z(j+3*abs(y)),1,6);v=rat(z(j-3*abs(y)),1,6)
        ca=add(mul(ROOT3,X),rat(ROOT3,abs(y),3))
        cb=sub(mul(ROOT3,X),rat(ROOT3,abs(y),3))
        ah=div(ca,scale(v,2));bh=div(cb,scale(u,2))
        aq=div(p,q);bq=div(q,p)
        delta=add(ab(sub(ah,aq)),ab(sub(bh,bq)))
        width_t=add(aq,bq);width_s=add(ah,bh)
        if delta[0]>0:
            rt=hi(div(width_t,delta));rs=hi(div(width_s,delta))
        else: rt=rs=1<<42   # Effectively omit the inequality in this box.
        mt=div(add(aq,max2(aq,ah)),width_t)
        ms=div(add(ah,max2(ah,aq)),width_s)
        shoulder=sub(div(mul(p,q),scale(u,3)),scale(v,2))
        s0=sub(sub(H,X),z(1));s1=sub(H,X)
        e0=neg(add(H,X));e1=min2(add(s1,z(1)),neg(s0))
        self.bounds=[lo(X),hi(X),lo(H),hi(H),lo(u),lo(v),lo(q),hi(q),
                     lo(s0),hi(s1),lo(e0),hi(e1),rt,rs,hi(mt),hi(ms),lo(shoulder)]
    @staticmethod
    def samples(V,n):
        for (p,q),(x,y) in zip(V,V[1:]+V[:1]):
            dv=sub(x,p),sub(y,q)
            for j in range(n):
                yield (add(p,rat(dv[0],j,n)),add(q,rat(dv[1],j,n)))
    @staticmethod
    def row(f,g):
        return [lo(f),hi(f),lo(g),hi(g)]
    def table(self,n):
        rows=[]
        for x,y in self.samples(self.V,n):
            for i in range(3):
                off=(add(y,z(i)) if i<2 else neg(y))
                aa,bb=self.square_slopes; w1,w2=self.wedge_parts
                r1=sub(mul(aa,off),x);r2=sub(mul(bb,off),x)
                rows += [2,*self.row(sub(r1,w1),aa),*self.row(sub(r2,w2),bb),
                         2,*self.row(add(r1,w1),aa),*self.row(add(r2,w2),bb)]
        for x,y in self.samples(self.T,n):
            for i in range(3):
                off=(sub(y,z(i)) if i<2 else neg(y))
                lows=[];highs=[]
                for positive,slope,const in self.normals:
                    a=neg(slope) if i<2 else slope
                    b=sub(add(x,mul(slope,off)),const)
                    (lows if positive else highs).extend(self.row(b,a))
                rows += [len(lows)//4,*lows,len(highs)//4,*highs]
        return rows

def group(arg):
    binary,j,y,ks=arg
    p=subprocess.Popen([binary],stdin=subprocess.PIPE,stdout=subprocess.PIPE,text=True,bufsize=1)
    answer=[]
    for k in ks:
        sh=Shape(j,y,k)
        tries=[]
        for n,budget in ((6,4000),(8,9000),(12,40000)):
            line=[j,y,k,10*n,budget,*sh.bounds,*sh.table(n)]
            p.stdin.write(" ".join(map(str,line))+"\n")
            p.stdin.flush()
            row=tuple(map(int,p.stdout.readline().split()))
            assert len(row)==8 and row[:4]==(j,y,k,10*n)
            tries.append(row)
            if row[-2:]==(0,0):break
        answer.append(tries)
    p.stdin.close();assert p.wait()==0
    return j,y,answer

def plan(a):
    if a.manifest:
        rows=[json.loads(x) for x in a.manifest.read_text().splitlines()]
        assert rows and rows[-1]["vertex"]==a.vertex and rows[-1]["rows"]==len(rows)-1
        assert sum(len(r["survivors"]) for r in rows[:-1])==rows[-1]["fail"]
        groups=[(r["j"],r["y"],tuple(v[0] for v in r["survivors"]))
                for r in rows[:-1] if r["survivors"]]
        return groups+([] if a.vertex else [(j,-y,k) for j,y,k in groups])
    assert a.lower is not None and a.upper is not None and a.lower<=a.upper
    if a.vertex:
        g=[(m,0) for m in range(a.lower+(a.lower%2),a.upper+1,2)]
    else:
        g=[(j,y) for j in range(1,isqrt(a.upper)+1) for t in range(1,(j-1)//3+1)
           if (j-t)%2==0 and a.lower<=j*j+3*t*t<=a.upper for y in (t,-t)]
    return [(j,y,tuple(range(1,isqrt(isqrt((((j*j+3*y*y)**2)-1)//12))+1))) for j,y in g]

def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("lower",type=int,nargs="?");p.add_argument("upper",type=int,nargs="?")
    p.add_argument("--workers",type=int,default=5);p.add_argument("--vertex",action="store_true")
    p.add_argument("--manifest",type=Path)
    p.add_argument("--rectangular",action="store_true")
    a=p.parse_args()
    groups=plan(a)
    print("GROUP_COUNT",len(groups),"ENTRIES",sum(len(k) for j,y,k in groups),flush=True)
    src=Path(__file__).with_name("rectangle_center_mask.cpp" if a.rectangular else "interval_center_mask.cpp")
    with tempfile.TemporaryDirectory(prefix="dudeney_interval_shapes_") as temp:
        binary=Path(temp)/"check"
        subprocess.run(["g++","-O3","-std=c++17","-Wall","-Wextra",str(src),"-o",str(binary)],check=True)
        with ProcessPoolExecutor(max_workers=a.workers) as ex:
            for f in as_completed([ex.submit(group,(str(binary),j,y,ks)) for j,y,ks in groups]):
                j,y,rows=f.result()
                for seq in rows:
                    for r in seq:print(*r)
                print("GROUP",j,y,len(rows),"unresolved",*[rr[-1][2] for rr in rows if rr[-1][-2:]!=(0,0)],flush=True)
if __name__=="__main__":main()
