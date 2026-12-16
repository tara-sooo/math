#!/usr/bin/env python3
"""Exact convex full-cover formula and rational enclosure for fixed polygon shapes.

Motion parameters: s,e,r0,rg,rh. Forward maps in centered host coordinates
(X,Y) -> (X+r0,Y+s), (X+rg,Y+s+1), (X+rh,-Y+e).
Definitions and inputs are immutable; this uses only an optional local libz3.
"""
import argparse
import ctypes as ct
import ctypes.util
from fractions import Fraction as F
from itertools import combinations, permutations
from pathlib import Path
import sys

BASE=Path(__file__).resolve().parent.parent/"round-24"
sys.path.insert(0,str(BASE))
import nonhorizontal_regular_hall as ff
from nonhorizontal_regular_hall import K,Q3,ROOT3,U,Z,coerce

nvars=5
names=("s","e","r0","rg","rh")
O=coerce(1)
empty=(Z,)*(nvars+1)

def affine(const=Z,**vs):
    return (coerce(const),)+tuple(coerce(vs.get(k,Z)) for k in names)
def add(a,b):return tuple(x+y for x,y in zip(a,b))
def mul(q,a):return tuple(q*x for x in a)
def neg(a):return mul(-O,a)
def subtract(a,b):return add(a,neg(b))
def dot(a,b):return sum((u*v for u,v in zip(a,b)),Z)
def cross(a,b):return a[0]*b[1]-a[1]*b[0]

def rows(poly):
    out=[]
    for (x,y),(X,Y) in zip(poly,poly[1:]+poly[:1]):
        normal=(Y-y,x-X)
        out.append((normal,affine(dot(normal,(x,y)))))
    return out

def transformed(other,reverse=False):
    # n.(preimage of z) <= b: strip orientation/shift signs are exact.
    out=[]
    for i,r in enumerate(names[2:]):
        label=[]
        for (nx,ny),c in rows(other):
            if not reverse:
                if i<2: label.append(((nx,ny),add(c,affine(-ny*i,s=-ny,**{r:-nx}))))
                else: label.append(((nx,-ny),add(c,affine(e=-ny,**{r:-nx}))))
            else:
                if i<2: label.append(((nx,ny),add(c,affine(ny*i,s=ny,**{r:nx}))))
                else: label.append(((nx,-ny),add(c,affine(e=-ny,**{r:nx}))))
        out.append(label)
    return out

def conj(xs):
    seq=list(dict.fromkeys(xs))
    if "false" in seq:return "false"
    seq=[s for s in seq if s!="true"]
    return seq[0] if len(seq)==1 else ("(and "+" ".join(seq)+")" if seq else "true")

def disj(xs):
    seq=list(dict.fromkeys(xs))
    if "true" in seq:return "true"
    seq=[s for s in seq if s!="false"]
    return seq[0] if len(seq)==1 else ("(or "+" ".join(seq)+")" if seq else "false")

def positive_circuits(constraints):
    # Nonzero normals. A nonnegative zero-normal relation has a support-minimal
    # positive generating circuit of size 2 or 3.
    for (n,a),(m,b) in combinations(constraints,2):
        if cross(n,m).s()==0 and dot(n,m).s()<0:
            k=0 if n[0].s()!=0 else 1
            w=n[k] if n[k].s()>0 else -n[k]
            v=m[k] if m[k].s()>0 else -m[k]
            yield add(mul(v,a),mul(w,b))
    for (n,a),(m,b),(p,c) in combinations(constraints,3):
        u,v,w=cross(m,p),cross(p,n),cross(n,m)
        signs=(u.s(),v.s(),w.s())
        if signs==(1,1,1):yield add(add(mul(u,a),mul(v,b)),mul(w,c))
        if signs==(-1,-1,-1):yield add(add(mul(-u,a),mul(-v,b)),mul(-w,c))

def edge_interval(C,p,q):
    d=tuple(y-x for x,y in zip(p,q))
    ls=[empty];us=[affine(1)];direct=[]
    for n,b in C:
        slope=dot(n,d)
        rhs=add(b,affine(-dot(n,p)))
        sig=slope.s()
        if sig==0:direct.append(rhs)
        else:(us if sig>0 else ls).append(mul(O/slope,rhs))
    return ls,us,direct

def smtnum(q):
    q=F(q)
    if q<0:return "(- "+smtnum(-q)+")"
    if q.denominator==1:return str(q.numerator)
    return "(/ %s %s)" % (q.numerator,q.denominator)
def smtsum(xs):
    seq=[x for x in xs if x!="0"]
    return seq[0] if len(seq)==1 else ("(+ "+" ".join(seq)+")" if seq else "0")
def smtmon(q,m):
    if q==0:return "0"
    if q==1:return m
    return "(* "+smtnum(q)+" "+m+")"

def symbolic(a):
    return smtsum([smtnum(a.c.a),smtmon(a.c.b,"rt"),smtmon(a.d.a,"u"),smtmon(a.d.b,"(* rt u)")])

class Formula:
    def __init__(self,mode,bound,scale,seconds):
        self.mode=mode
        self.bound=bound
        self.scale=scale
        self.seconds=seconds
        self.by={}
        self.defs=[]
    def atom(self,a,strict=False):
        if not any(x.s() for x in a[1:]):
            return "true" if a[0].s() > (-1 if not strict else 0) else "false"
        # Positive normalization brings algebraic row duplicates together.
        pivot=next(w for w in a[1:] if w.s())
        a=mul(O/(pivot if pivot.s()>0 else -pivot),a)
        key=(a,strict)
        if key in self.by:return self.by[key]
        name="a"+str(len(self.defs))
        self.by[key]=name
        op=">" if strict and self.mode!="outer" else ">="
        if self.mode=="algebraic":
            val=smtsum([symbolic(a[0])]+["(* "+symbolic(w)+" "+x+")" for x,w in zip(names,a[1:]) if w.s()])
        else:
            q=self.scale
            ints=tuple((q*w).floor() for w in a)
            # Coefficient w is in [floor(Qw),floor(Qw)+1]/Q, or known exact.
            # On [-B,B]^5 the total scaled error is bounded by err.
            weight=(1,)+(self.bound,)*nvars
            err=sum(b for i,w,b in zip(ints,a,weight) if (q*w-coerce(i)).s()!=0)
            constant=ints[0]+(err if self.mode=="outer" else -err)
            val=smtsum([smtnum(constant)]+[smtmon(w,x) for x,w in zip(names,ints[1:])])
        self.defs.append("(define-fun "+name+" () Bool ("+op+" "+val+" 0))")
        return name
    def cover(self,host,other,reverse):
        C=transformed(other,reverse)
        hostrows=rows(host)
        conditions=[]
        for p,q in zip(host,host[1:]+host[:1]):
            chains=[];I=[edge_interval(ci,p,q) for ci in C]
            start=[conj(self.atom(add(b,affine(-dot(n,p)))) for n,b in ci) for ci in C]
            end=[conj(self.atom(add(b,affine(-dot(n,q)))) for n,b in ci) for ci in C]
            overlap={}
            for i,j in combinations(range(3),2):
                L=I[i][0]+I[j][0];H=I[i][1]+I[j][1]
                overlap[i,j]=conj([*(self.atom(d) for d in I[i][2]+I[j][2]),
                                   *(self.atom(subtract(h,l)) for l in L for h in H)])
            for length in range(1,4):
                for seq in permutations(range(3),length):
                    chains.append(conj([start[seq[0]],end[seq[-1]]]+[
                        overlap[tuple(sorted((u,v)))] for u,v in zip(seq,seq[1:])]))
            conditions.append(disj(chains))
        nerve=[]
        for i,j in combinations(range(3),2):
            # Empty pair: an actual strictly negative weighted RHS.
            nerve.append(disj(self.atom(neg(x),strict=True)
                      for x in positive_circuits(hostrows+C[i]+C[j])))
        nerve.append(conj(self.atom(x) for x in positive_circuits(hostrows+C[0]+C[1]+C[2])))
        conditions.append(disj(nerve))
        return conditions
    def build(self,polys):
        clauses=[assertion for i in range(2) for assertion in self.cover(polys[i],polys[1-i],bool(i))]
        prefix=["(set-logic "+("QF_NRA" if self.mode=="algebraic" else "QF_LRA")+")",
                "(set-option :timeout %d)"%(1000*self.seconds)]
        if self.mode=="algebraic":
            prefix.extend(["(declare-const rt Real)","(declare-const u Real)",
                "(assert (and (> rt 0) (= (* rt rt) 3) (> u 0) (= (* u u) "+
                smtsum([smtnum(ff.D.a),smtmon(ff.D.b,"rt")])+")))"])
        for x in names:
            prefix.extend(["(declare-const "+x+" Real)",
                "(assert (<= "+smtnum(-self.bound)+" "+x+"))",
                "(assert (<= "+x+" "+smtnum(self.bound)+"))"])
        return "\n".join(prefix+self.defs+["(assert "+c+")" for c in clauses]+["(check-sat)",""])

def shape(j,y,k):
    assert j>0 and abs(y)*3<j and (j-y)%2==0 and k>0
    ff.D=Q3(-k*k,F(j*j+3*y*y,6))
    assert ff.D.s()>0
    x,b=ROOT3*F(y,3),coerce(F(j,3));V=[]
    for _ in range(6):
        V.append((x,b))
        x,b=(x-ROOT3*b)/2,(ROOT3*x+b)/2
    T=[((-U+k)/2,(-k-U)/2),((U+k)/2,(k-U)/2),
       ((U-k)/2,(k+U)/2),((-U-k)/2,(-k+U)/2)]
    def absx(w):return w if w.s()>=0 else -w
    bound=max((max(absx(p[i]) for p in V)+max(absx(p[i]) for p in T)).floor()+1 for i in range(2))
    return (V,T),bound

def local_z3(s):
    path=ctypes.util.find_library("z3")
    if not path:return "no local libz3, use --write with an SMT-LIB solver"
    z=ct.CDLL(path)
    z.Z3_mk_config.restype=ct.c_void_p
    z.Z3_mk_context.argtypes=[ct.c_void_p];z.Z3_mk_context.restype=ct.c_void_p
    z.Z3_del_config.argtypes=[ct.c_void_p];z.Z3_del_context.argtypes=[ct.c_void_p]
    z.Z3_eval_smtlib2_string.argtypes=[ct.c_void_p,ct.c_char_p]
    z.Z3_eval_smtlib2_string.restype=ct.c_char_p
    cfg=z.Z3_mk_config();ctx=z.Z3_mk_context(cfg);z.Z3_del_config(cfg)
    value=z.Z3_eval_smtlib2_string(ctx,s.encode()).decode()
    z.Z3_del_context(ctx)
    return value.strip()

def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("j",type=int);p.add_argument("y",type=int);p.add_argument("k",type=int)
    p.add_argument("--mode",choices=("outer","inner","algebraic"),default="outer")
    p.add_argument("--bits",type=int,default=24)
    p.add_argument("--seconds",type=int,default=20)
    p.add_argument("--write",type=Path,help="write the SMT-LIB input file (and do not solve)")
    a=p.parse_args()
    polygons,bound=shape(a.j,a.y,a.k)
    builder=Formula(a.mode,bound,1<<a.bits,a.seconds)
    smt=builder.build(polygons)
    if a.write is not None:
        a.write.write_text(smt)
        outcome="written SMT-LIB"
    else:outcome=local_z3(smt)
    print(a.j,a.y,a.k,a.mode,"bound",bound,"atoms",len(builder.defs),"bytes",len(smt),outcome,flush=True)
if __name__=="__main__":main()
