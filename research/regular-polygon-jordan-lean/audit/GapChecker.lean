import audit.Port36

/-!
Finite coloured-gap audit prototype for triangle--square. The real geometric
problem is separate: shapes, words and a perfect matching have to be
extracted from the Jordan configuration. Each clause here is a finite
necessary consequence, never an alternative definition of Jordan disk.
Even symbols are flats, odd symbols tips; symbol / 2 is its cell color.
-/
namespace CurvedJ3.AuditGap
open AuditPort

def table34 : List (List Shape) := [
  [S 0 0 2 true, S 0 2 1, S 0 2 1, S 3 0 1],
  [S 0 0 2 true, S 0 2 1, S 3 2 0],
  [S 0 0 2 true, S 0 4 0, S 3 0 1],
  [S 0 2 1, S 0 2 1, S 3 0 1 true],
  [S 0 2 1, S 0 2 1 true, S 3 0 1],
  [S 0 2 1, S 3 2 0 true],
  [S 0 2 1 true, S 3 2 0],
  [S 0 4 0, S 3 0 1 true],
  [S 0 4 0 true, S 3 0 1]]

def quotas (a : List Shape) (o : List Occupancy) (left : Bool) : List Nat :=
  (a.zip o).flatMap fun (x,y) =>
    if left then [y.s-x.r,x.r] else [y.t-x.v,x.v]

/-- Every available symbol, paired with the quota after one use. -/
def picks : List Nat → List (Nat × List Nat)
  | [] => []
  | c::cs => (if c=0 then [] else [(0,(c-1)::cs)]) ++
    (picks cs).map fun (i,v) => (i+1,c::v)

def words : Nat → List Nat → List (List Nat)
  | 0,_ => [[]]
  | k+1,q => (picks q).flatMap fun (i,v) => (words k v).map (List.cons i)

def capWords (q : List Nat) : List (List Nat) :=
  (picks q).flatMap fun (i,v) =>
    if i%2=1 then (words (q.sum-1) v).map (List.cons i) else []

/-- Every gap is assigned the number of its outgoing full side, in a cap
word starting at a true tip. Source numbers are 1..m; target m+1..m+n. -/
def rowNumbers (k : Nat) : List Nat → List Nat
  | [] => []
  | i::is => let j := k+i%2; j::rowNumbers j is

def removals {α : Type} : List α → List (α × List α)
  | [] => []
  | x::xs => (x,xs) :: (removals xs).map fun (e,y) => (e,x::y)

structure Layout where
  m : Nat
  l : Nat
  k : Nat
  colors : Array Nat
  succ : Array Nat
  rows : Array Nat
  keys : Array Nat
  sizes : Array Nat
  neg : Array Bool
  bothNeg : Bool
  deriving Inhabited

def layout (m : Nat) (sh : List Shape) (ys : List Occupancy)
    (a b : List Nat) : Layout := Id.run do
  let l := a.length
  let k := l+b.length
  let co := ((a++b).map (· / 2)).toArray
  let su := ((List.range k).map fun i =>
    if i+1=l then 0 else if i+1=k then l else i+1).toArray
  let keys := ((List.range k).map fun i =>
    let x := co[i]?.getD 0
    let y := co[(su[i]?.getD 0)]?.getD 0
    min x y * 8 + max x y).toArray
  return ⟨m,l,k,co,su,(rowNumbers 0 a ++ rowNumbers m b).toArray,keys,
    (sh.map fun v => v.r+v.v+v.w).toArray,(sh.map Shape.negative).toArray,
    ys.any fun y => y.negative && mixed y⟩

def mask (i : Nat) : Nat := 1 <<< i
def inside (a b : Nat) : Bool := (a &&& b) == a

def addAdj (g : Array Nat) (i j : Nat) :=
  g.modify i fun n => n ||| mask j

/-- Reject precisely the small disk cut and one-versus-one/two-full-sides
obstructions used by the independent audit. The superclass uses both endpoint
orientations together whenever colors allow them. -/
def leaf (L : Layout) (ps : List (Nat × Nat)) : Bool := Id.run do
  let co i := L.colors[i]?.getD 0
  let su i := L.succ[i]?.getD 0
  let rw i := L.rows[i]?.getD 0
  let mut cross := false
  let mut gp := Array.replicate L.k 0
  let mut rows := Array.replicate (L.k+1) 0
  for (i,j) in ps do
    if (i<L.l) != (j<L.l) then cross := true
    let ri := rw i
    let rj := rw j
    rows := addAdj (addAdj rows ri rj) rj ri
    for u in [i,su i] do
      for v in [j,su j] do
        if co u == co v then gp := addAdj (addAdj gp u v) v u
  if !cross && !L.bothNeg then return false
  for i in [:L.k] do
    let h := co i
    if !(L.neg[h]?.getD false) then
      let card := L.sizes[h]?.getD 0
      let a := gp[i]?.getD 0
      if 1 < card && inside a (mask i) then return false
      if 2 < card then
        for j in [i+1:L.k] do
          if co j == h && inside (a ||| (gp[j]?.getD 0)) (mask i ||| mask j) then
            return false
  -- For the two triangular rows under consideration L/M is neither 1 nor 2.
  -- Here we only test whether the image is exactly one or two whole target sides.
  for u in [1:L.m+1] do
    let vMask := rows[u]?.getD 0
    if vMask != 0 then
      let mut num := 0
      let mut complete := true
      for v in [1:L.k+1] do
        if (vMask &&& mask v) != 0 then
          num := num+1
          if v≤L.m || (rows[v]?.getD 0) != mask u then complete := false
      if complete && num≤2 then return false
  return true

def pairSearch (L : Layout) : Nat → List Nat → List (Nat × Nat) → Bool
  | 0,rest,ps => rest.isEmpty && leaf L ps
  | k+1,rest,ps => match rest with
    | [] => leaf L ps
    | i::is => (removals is).any fun (j,t) =>
      (L.keys[i]?.getD 0) == (L.keys[j]?.getD 0) && pairSearch L k t ((i,j)::ps)

def potential (m : Nat) (sh : List Shape) (ys : List Occupancy)
    (a b : List Nat) : Bool := Id.run do
  let L := layout m sh ys a b
  let parity := L.keys.foldl (fun n z => n ^^^ mask z) 0
  if parity != 0 then return false
  return pairSearch L (L.k/2) (List.range L.k) []

def possibleAt (m : Nat) (sh : List Shape) (ys : List Occupancy) : Bool :=
  let qs := quotas sh ys true
  let qt := quotas sh ys false
  let allowed := (List.range (min (source ys) (target ys)+1)).any fun c =>
    portTest ys c && longTest ys c
  if !allowed then false else
  let Bs := capWords qt
  (capWords qs).any fun a => Bs.any fun b => potential m sh ys a b

def possible34 (sh : List Shape) : Bool :=
  (allocations sh).any (possibleAt 3 sh)

end CurvedJ3.AuditGap
