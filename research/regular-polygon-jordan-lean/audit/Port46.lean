import Mathlib.Data.List.Basic

/-!
Independent compression of the six square--hexagon negative-Euler ledgers.
This file checks a finite implication and does not assume a geometric theorem:
a physical witness still has to supply the listed cap-count conditions.
No external solver, native_decide or additional axioms.
-/
namespace CurvedJ3.AuditPort
structure Shape where
  r : Nat
  v : Nat
  w : Nat
  negative : Bool
  deriving Repr, DecidableEq

structure Occupancy where
  s : Nat
  t : Nat
  negative : Bool
  deriving Repr, DecidableEq

def split (x : Shape) (u : Nat) : Occupancy :=
  ⟨x.r+u, x.v+(x.w-u), x.negative⟩

def allocations : List Shape → List (List Occupancy)
  | [] => [[]]
  | x::xs => (List.range (x.w+1)).flatMap fun u =>
      (allocations xs).map fun ys => split x u :: ys

theorem allocations_complete {xs : List Shape} {ys : List Occupancy}
    (h : List.Forall₂ (fun x y => ∃ u ≤ x.w, split x u = y) xs ys) :
    ys ∈ allocations xs := by
  induction h with
  | nil => simp [allocations]
  | cons h₁ _ ih =>
    obtain ⟨u,hu,rfl⟩ := h₁
    apply List.mem_flatMap.mpr
    refine ⟨u,List.mem_range.mpr (by omega),?_⟩
    exact List.mem_map.mpr ⟨_,ih,rfl⟩

def source (ys : List Occupancy) := (ys.map Occupancy.s).sum
def target (ys : List Occupancy) := (ys.map Occupancy.t).sum
def mixed (y : Occupancy) : Bool := 0 < y.s && 0 < y.t
def eligible (ys : List Occupancy) := ys.filter mixed

/-- A proper nonempty subset of vertices of a cyclic boundary contains at
most one fewer adjacent intervals than its cardinality. -/
def capBound (d l : Nat) := if d < l then d-1 else d

/-- Conditions on c, the number of interval pairs running between caps.
A disk color present on each cap but appearing just once on one of them
must use both distinct incident intervals there; hence c ≥ 2.
If c = 0 a unique negative non-disk must touch both caps, and no disk
can meet both. There is no length comparison in this predicate. -/
def portTest (ys : List Occupancy) (c : Nat) : Bool :=
  let u := eligible ys
  (c % 2 == source ys % 2) && (c % 2 == target ys % 2) &&
  (c ≤ capBound (source u) (source ys)) &&
  (c ≤ capBound (target u) (target ys)) &&
  (c != 0 || (u.any Occupancy.negative && u.all Occupancy.negative)) &&
  (2 ≤ c || u.all (fun y => y.negative || (1 < y.s && 1 < y.t)))

def possible (sh : List Shape) : Bool :=
  (allocations sh).any fun ys =>
    (List.range (min (source ys) (target ys) + 1)).any fun c => portTest ys c

def S (r v w : Nat) (negative := false) : Shape := ⟨r,v,w,negative⟩

/-- Same six shape multisets as the square--hexagon negative-resource table;
the per-placement virtual resources are irrelevant here. -/
def table46 : List (List Shape) := [
  [S 0 0 2 true, S 0 3 0, S 0 3 0, S 2 0 1, S 2 0 1],
  [S 0 0 2 true, S 0 3 0, S 0 3 0, S 4 0 0],
  [S 0 3 0, S 0 3 0, S 2 0 1, S 2 0 1 true],
  [S 0 3 0, S 0 3 0, S 4 0 0 true],
  [S 0 3 0, S 0 3 0 true, S 2 0 1, S 2 0 1],
  [S 0 3 0, S 0 3 0 true, S 4 0 0]]

theorem checked46 : table46.any possible = false := by rfl

theorem no_port_46 {sh : List Shape} {ys : List Occupancy} {c : Nat}
    (hs : sh ∈ table46) (ha : List.Forall₂
      (fun x y => ∃ u ≤ x.w, split x u = y) sh ys)
    (hc : c ≤ min (source ys) (target ys)) (ht : portTest ys c = true) : False := by
  have h₁ : (List.range (min (source ys) (target ys)+1)).any (fun i => portTest ys i) = true :=
    List.any_eq_true.mpr ⟨c,List.mem_range.mpr (by omega),ht⟩
  have h₂ : possible sh = true := List.any_eq_true.mpr ⟨ys,allocations_complete ha,h₁⟩
  have h₃ : table46.any possible = true := List.any_eq_true.mpr ⟨sh,hs,h₂⟩
  rw [checked46] at h₃
  contradiction

#print axioms no_port_46
end CurvedJ3.AuditPort
