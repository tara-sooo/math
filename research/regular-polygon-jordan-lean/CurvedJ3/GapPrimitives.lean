import audit.GapChecker
import Init.Data.Range.Lemmas

/-! Transparent invariants of the independent imperative gap checker. -/
namespace CurvedJ3.GapMachine
open AuditGap
abbrev col (L : Layout) (i : Nat) := L.colors[i]?.getD 0
abbrev nx (L : Layout) (i : Nat) := L.succ[i]?.getD 0
abbrev row (L : Layout) (i : Nat) := L.rows[i]?.getD 0
abbrev atN (g : Array Nat) (i : Nat) := g[i]?.getD 0
abbrev State := Bool × Array Nat × Array Nat

def put (g : Array Nat) (i j : Nat) := addAdj (addAdj g i j) j i

def putColor (L : Layout) (g : Array Nat) (i j : Nat) :=
  if col L i == col L j then put g i j else g

def tick (L : Layout) (s : State) (p : Nat×Nat) : State :=
  let i:=p.1; let j:=p.2
  let g:=putColor L s.2.1 i j
  let g:=putColor L g i (nx L j)
  let g:=putColor L g (nx L i) j
  let g:=putColor L g (nx L i) (nx L j)
  ((if (i<L.l)!=(j<L.l) then true else s.1),g,put s.2.2 (row L i) (row L j))

def start (L : Layout) : State := (false,Array.replicate L.k 0,Array.replicate (L.k+1) 0)
def build (L : Layout) (ps : List (Nat×Nat)) := ps.foldl (tick L) (start L)

abbrev Probe := Option Bool × Unit
abbrev pass : Id (ForInStep Probe) := .yield (none,())
abbrev fail : Id (ForInStep Probe) := .done (some false,())

def smallBody (L : Layout) (g : Array Nat) (i : Nat) (_ : Probe) : Id (ForInStep Probe) := do
  let h := col L i
  if !(L.neg[h]?.getD false) then
    let card := L.sizes[h]?.getD 0
    let a := atN g i
    if 1 < card && inside a (mask i) then return .done (some false,())
    if 2 < card then
      let s ← forIn [i+1:L.k] (none,()) (fun j (_ : Probe) =>
        if col L j == h && inside (a ||| atN g j) (mask i ||| mask j) then fail else pass)
      match s.1 with
      | some r => return .done (some r,())
      | none => return .yield (none,())
  return .yield (none,())

def hits (a : Nat) (v : Nat) := (a &&& mask v)!=0

def scanBack (L : Layout) (rs : Array Nat) (u : Nat) (v : Nat) (s : Nat × Bool) : Id (ForInStep (Nat × Bool)) :=
  if hits (atN rs u) v then
    if v≤L.m || atN rs v != mask u then .yield (s.1+1,false) else .yield (s.1+1,s.2)
  else .yield s

def rowBody (L : Layout) (rs : Array Nat) (u : Nat) (_ : Probe) : Id (ForInStep Probe) := do
  let vMask := atN rs u
  if vMask != 0 then
    let s ← forIn [1:L.k+1] (0,true) (scanBack L rs u)
    if s.2 && s.1≤2 then return .done (some false,())
  return .yield (none,())

def leafState (L : Layout) (s : State) : Bool := Id.run do
  if !s.1 && !L.bothNeg then return false
  let p ← forIn [:L.k] (none,()) (smallBody L s.2.1)
  match p.1 with
  | some r => return r
  | none =>
    let p ← forIn [1:L.m+1] (none,()) (rowBody L s.2.2)
    match p.1 with
    | some r => return r
    | none => return true

structure Bounds (L : Layout) (g : Array Nat) : Prop where
  one : ∀ i, i<L.k → L.neg[col L i]?.getD false=false →
    1<L.sizes[col L i]?.getD 0 → inside (atN g i) (mask i)=false
  two : ∀ i j, i<j → j<L.k → L.neg[col L i]?.getD false=false → col L i=col L j →
    2<L.sizes[col L i]?.getD 0 → inside (atN g i ||| atN g j) (mask i ||| mask j)=false

end CurvedJ3.GapMachine
