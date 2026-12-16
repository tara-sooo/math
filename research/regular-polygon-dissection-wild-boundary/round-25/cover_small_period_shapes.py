#!/usr/bin/env python3
"""Certified finite sample covers across neighbor orientations or an integer norm annulus."""
from fractions import Fraction as F
from math import floor, sqrt
from pathlib import Path
import subprocess
import tempfile
import sys
base_dir=Path(__file__).resolve().parent.parent/'round-24'
sys.path.insert(0,str(base_dir))
import nonhorizontal_regular_hall as field
from nonhorizontal_regular_hall import Candidate, Q3, U, Z, coerce

def checked_floor(self):
    # A floating seed only picks a starting integer. Both final inequalities
    # are corrected using exact algebraic comparisons in the archived field.
    root3 = sqrt(3)
    seed = floor(float(self.c.a) + root3*float(self.c.b)
                 + (float(self.d.a) + root3*float(self.d.b))
                   * sqrt(float(field.D.a) + root3*float(field.D.b)))
    while self < field.coerce(seed):
        seed -= 1
    while field.coerce(seed+1) <= self:
        seed += 1
    return seed

field.K.floor = checked_floor

SCALE=1<<20

def outward_affine(intercept,slope):
    return (intercept*SCALE).floor(),(slope*SCALE).floor()

def sample_masks(cand, c_source, subdivisions):
    V=[(x,y-coerce(c_source)) for x,y in cand.v]
    k=cand.k
    T=[((-U+k)/2,(-k-U)/2),((U+k)/2,(k-U)/2),
       ((U-k)/2,(k+U)/2),((-U-k)/2,(-k+U)/2)]
    wedge=cand.area/2
    def samp(P):
        return [(x+(X-x)*F(i,subdivisions),y+(Y-y)*F(i,subdivisions))
                for j,(x,y) in enumerate(P)
                for X,Y in [P[(j+1)%len(P)]]
                for i in range(subdivisions)]
    lower_upper=[]
    # r_i denotes effective horizontal displacement from centered S to centered T.
    # Center differences are s=c-C and e=-c-C in absolute vertical coordinates.
    for x,y in samp(V):
        row=[]
        for i in range(3):
            off=y+int(i==1) if i<2 else -y
            lower=[outward_affine((-wedge-k*off)/U-x,-coerce(k)/U),
                   outward_affine((-wedge+U*off)/k-x,U/k)]
            upper=[outward_affine((wedge-k*off)/U-x,-coerce(k)/U),
                   outward_affine((wedge+U*off)/k-x,U/k)]
            row.append((lower,upper))
        lower_upper.append(row)
    for x,y in samp(T):
        row=[]
        for i in range(3):
            off=y-int(i==1) if i<2 else -y
            sign=-1 if i<2 else 1
            lower=[];upper=[]
            for j,(p,q) in enumerate(V):
                P,Q=V[(j+1)%len(V)]
                nx=Q-q;ny=p-P
                c=nx*p+ny*q
                assert nx!=Z
                # nx*(x-r)+ny*(off+sign*variable) <= c.
                f=outward_affine(x+(ny*off-c)/nx,sign*ny/nx)
                (lower if nx>Z else upper).append(f)
            row.append((lower,upper))
        lower_upper.append(row)
    return lower_upper

def transmit(process,j,y,k,subdivisions,budget):
    # Motion coefficients of this constructor are used to validate the
    # shape/orientation and initialize U. The cover equations below depend
    # on those shapes alone, not on the constructor's dummy shifts.
    dummy=Candidate(j,y,k,2,k,1,0,0,0,0)
    table=sample_masks(dummy,F(0),subdivisions)
    line=[j,y,k,len(table),budget]
    for row in table:
        for lower,upper in row:
            for fs in [lower,upper]:
                line.append(len(fs))
                for b,a in fs:
                    line.extend([b,a])
    process.stdin.write(" ".join(map(str,line))+"\n")
    process.stdin.flush()
    line=process.stdout.readline()
    assert line
    return tuple(map(int,line.split()))

from types import SimpleNamespace
import concurrent.futures,sys

def shape(j,y,k):
    denom=j*j+3*y*y
    A=field.ROOT3*F(denom,6)
    field.D=Q3(-k*k,F(denom,6))
    assert field.D>Q3()
    x=field.ROOT3*F(y,3); b=coerce(F(j,3))
    V=[]
    for _ in range(6):
        V.append((x,b))
        x,b=(x-field.ROOT3*b)/2,(field.ROOT3*x+b)/2
    assert max(field.abs_k(b) for x,b in V)+(U+k)/2<coerce(60)
    return SimpleNamespace(v=V,k=k,area=A)

def transmit_shape(process,j,y,k,n,budget):
    sh=shape(j,y,k)
    table=sample_masks(sh,F(0),n)
    line=[j,y,k,len(table),budget]
    for row in table:
        for lower,upper in row:
            for fs in [lower,upper]:
                line.append(len(fs))
                for b,a in fs:line.extend([b,a])
    process.stdin.write(" ".join(map(str,line))+"\n")
    process.stdin.flush()
    out=process.stdout.readline().strip()
    assert out
    return tuple(map(int,out.split()))

def group(data):
    binary,j,y=data
    p=subprocess.Popen([binary],stdin=subprocess.PIPE,stdout=subprocess.PIPE,text=True,bufsize=1)
    reviewed=[]
    for k in range(1,80):
        if not Q3(k*k)<Q3(0,F(j*j+3*y*y,6)):break
        row=transmit_shape(p,j,y,k,6,5000)
        all_rows=[row]
        if row[-2:]!=(0,0):
            row=transmit_shape(p,j,y,k,8,12000)
            all_rows.append(row)
        if row[-2:]!=(0,0):
            row=transmit_shape(p,j,y,k,12,18000)
            all_rows.append(row)
        if row[-2:]!=(0,0):
            row=transmit_shape(p,j,y,k,12,25000)
            all_rows.append(row)
        reviewed.append(all_rows)
    p.stdin.close();assert p.wait()==0
    return j,y,reviewed

def main():
    source=base_dir/"center_cover_checker.cpp"
    if len(sys.argv)==1:
        groups=[(70,16),(72,12),(74,16),(70,20)]
        print("NEIGHBOR_ORIENTATIONS",groups,flush=True)
    elif len(sys.argv)==3:
        dlo,dhi=map(int,sys.argv[1:])
        from math import isqrt
        groups=[(J,Y) for J in range(1,isqrt(dhi)+1) for Y in range(1,(J-1)//3+1)
                if (J-Y)%2==0 and dlo<=J*J+3*Y*Y<=dhi]
        print("NORM_RANGE",dlo,dhi,"UNSIGNED_GENERIC_ORIENTATIONS",len(groups),flush=True)
    else:
        raise SystemExit("usage: cover_small_period_shapes.py [D_min D_max]")
    with tempfile.TemporaryDirectory(prefix="dudeney_shape_batch_") as temp:
        binary=Path(temp)/"checker"
        subprocess.run(["g++","-std=c++17","-O3","-Wall","-Wextra",str(source),
                        "-o",str(binary)],check=True)
        with concurrent.futures.ProcessPoolExecutor(max_workers=6) as ex:
            futures=[ex.submit(group,(str(binary),j,y)) for j,Y in groups for y in [Y,-Y]]
            for f in concurrent.futures.as_completed(futures):
                j,y,rows=f.result()
                for rr in rows:
                    for r in rr:print(*r,flush=False)
                unresolved=[rr[-1][2] for rr in rows if rr[-1][-2:]!=(0,0)]
                print("GROUP",j,y,len(rows),"unresolved",*unresolved,flush=True)

if __name__=="__main__":
    main()
