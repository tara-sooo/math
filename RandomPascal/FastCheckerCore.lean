import RandomPascal.Certificate

/-!
A cache-friendly implementation of the exact integer checker. It evaluates
the potential at each of the eight outputs once per ray, and constructs
the four weight vectors once per certificate. Equivalence with the
original checker is a separate Lean theorem.
-/

namespace RandomPascal

structure Oct where
  a0 : Int
  a1 : Int
  a2 : Int
  a3 : Int
  a4 : Int
  a5 : Int
  a6 : Int
  a7 : Int

def oct (f : Nat → Int) : Oct :=
  ⟨f 0,f 1,f 2,f 3,f 4,f 5,f 6,f 7⟩

def dot8 (u v : Oct) : Int :=
  u.a0*v.a0+u.a1*v.a1+u.a2*v.a2+u.a3*v.a3+
  u.a4*v.a4+u.a5*v.a5+u.a6*v.a6+u.a7*v.a7

def rayBase (c : Certificate) (x : V4) : Int :=
  -f6 c (left3 x)-f6 c (right3 x)+2*(h6 c (left3 x)-h6 c (right3 x))

def rayValues (c : Certificate) (x : V4) : Oct :=
  oct (fun z => 2*f6 c (output x z))

def weightVector (c : Certificate) (k : Nat) : Oct :=
  oct (weights c k)

structure Prepared where
  scale : Int
  ws : Oct

def prepare (c : Certificate) : List Prepared :=
  (List.range 4).map fun k => ⟨bin3 k*c.den^3, weightVector c k⟩

def checkPrepared (c : Certificate) (ps : List Prepared) (x : V4) : Bool :=
  let b := rayBase c x
  let fs := rayValues c x
  ps.all fun q => decide ((q.scale*b+dot8 q.ws fs)*100000 ≥
    12*D*q.scale*(x.a+x.b+x.c+x.d))

def checkAllFast (c : Certificate) (rs : Array V4) : Bool :=
  let ps := prepare c
  rs.all (checkPrepared c ps)

end RandomPascal
