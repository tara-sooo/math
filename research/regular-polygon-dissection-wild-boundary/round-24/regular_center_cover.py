#!/usr/bin/env python3
"""Generate outward intervals over Q(sqrt(3),U) and run the exact C++ cover."""
from fractions import Fraction as F
from math import floor, sqrt
from pathlib import Path
import subprocess
import tempfile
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

def main():
    source=Path(__file__).resolve().with_name("center_cover_checker.cpp")
    with tempfile.TemporaryDirectory(prefix="dudeney_exact_cover_") as temp:
        binary=Path(temp)/"checker"
        subprocess.run(["g++","-std=c++17","-O3","-Wall","-Wextra",str(source),
                        "-o",str(binary)],check=True)
        p=subprocess.Popen([str(binary)],stdin=subprocess.PIPE,stdout=subprocess.PIPE,
                           text=True,bufsize=1)
        rows=[]
        for y in (16,-16):
            for k in range(1,42):
                assert Q3(k*k)<Q3(0,F(5952,6))
                row=transmit(p,72,y,k,6,30000)
                print(*row,flush=True)
                rows.append(row)
        refinements=[]
        for j,y,k,n,seen,out,small,remaining in rows:
            if small or remaining:
                r=transmit(p,j,y,k,8,150000)
                print("REFINEMENT",*r,flush=True)
                refinements.append(r)
        p.stdin.close()
        assert p.wait()==0
    assert {(y,k) for _,y,k,_,_,_,_,_ in refinements}=={(16,6),(-16,41)}
    assert all(r[-2:]==(0,0) for r in refinements)
    final_trees=[r for r in rows if r[-2:]==(0,0)]+refinements
    assert len(final_trees)==82
    print("FINAL",len(final_trees),sum(r[4] for r in final_trees),
          sum(r[5] for r in final_trees),flush=True)

if __name__=="__main__":
    main()
