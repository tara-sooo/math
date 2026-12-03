import Mathlib

/-! Round 9: finite parity bridge for B8/F25. Edge IDs are retained.
No planar topology is assumed here. Local mesh refinement must later
instantiate the endpoint and dual-face data. -/
namespace DudeneyReflections.E.Round9
open scoped BigOperators
abbrev Bit := ZMod 2

def charge {V E : Type*} [DecidableEq V] [Fintype E]
    (tail head : E → V) (z : E → Bit) (v : V) : Bit :=
  ∑ e, ((if head e = v then z e else 0) - (if tail e = v then z e else 0))

def EvenMask {V E : Type*} [DecidableEq V] [Fintype E]
    (tail head : E → V) (z : E → Bit) : Prop :=
  ∀ v, charge tail head z v = 0

theorem charge_sub {V E : Type*} [DecidableEq V] [Fintype E]
    (tail head : E → V) (x y : E → Bit) (v : V) :
    charge tail head (fun e => x e-y e) v =
      charge tail head x v-charge tail head y v := by
  unfold charge
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro e _
  split_ifs <;> ring

theorem charge_mul {V E : Type*} [DecidableEq V] [Fintype E]
    (tail head : E → V) (x : E → Bit) (a : Bit) (v : V) :
    charge tail head (fun e => a*x e) v = a*charge tail head x v := by
  unfold charge
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro e _
  split_ifs <;> ring

/-- Inserting a chord with new edge ID none. A cycle through that
edge is supplied by one of the two new convex cell boundaries. -/
def chordEnd {V E : Type*} (f : E → V) (v : V) : Option E → V :=
  fun e => e.elim v f

def zeroExtend {E : Type*} (z : E → Bit) : Option E → Bit :=
  fun e => e.elim 0 z

theorem chord_zero_iff {V E : Type*} [DecidableEq V] [Fintype E]
    (tail head : E → V) (a b : V) (z : E → Bit) :
    EvenMask (chordEnd tail a) (chordEnd head b) (zeroExtend z) ↔
    EvenMask tail head z := by
  unfold EvenMask
  simp [charge,Fintype.sum_option,chordEnd,zeroExtend]

/-- Chord step, with arbitrary even mask decomposed into old cycle
and a multiple of a single new cell boundary. No dimension oracle. -/
theorem chord_decompose {V E : Type*} [DecidableEq V] [Fintype E]
    (tail head : E → V) (a b : V)
    (c z : Option E → Bit)
    (hc : EvenMask (chordEnd tail a) (chordEnd head b) c)
    (hc1 : c none=1)
    (hz : EvenMask (chordEnd tail a) (chordEnd head b) z) :
    ∃ x : E → Bit, EvenMask tail head x ∧
      ∀ e, z e=zeroExtend x e+z none*c e := by
  let x : E → Bit := fun e => z (some e)-z none*c (some e)
  have hx : zeroExtend x = fun e => z e-z none*c e := by
    funext e
    cases e with
    | none => simp [zeroExtend,hc1]
    | some e => rfl
  refine ⟨x, (chord_zero_iff tail head a b x).mp ?_,?_⟩
  · intro v
    rw [hx,charge_sub,charge_mul,hz v,hc v,mul_zero,sub_zero]
  · intro e
    rw [hx]
    ring

/-- Subdivide edge none of Option E. New vertex none and new
edge none (of Option (Option E)) do not identify existing IDs. -/
def splitTail {V E : Type*} (tail : Option E → V) :
    Option (Option E) → Option V
  | none => none
  | some e => some (tail e)

def splitHead {V E : Type*} (head : Option E → V) :
    Option (Option E) → Option V
  | none => some (head none)
  | some none => none
  | some (some e) => some (head (some e))

def splitLift {E : Type*} (z : Option E → Bit) : Option (Option E) → Bit
  | none => z none
  | some e => z e

theorem split_vertex_balance {V E : Type*} [DecidableEq V] [Fintype E]
    (tail head : Option E → V) (z : Option (Option E) → Bit) :
    charge (splitTail tail) (splitHead head) z none =
      z (some none)-z none := by
  simp [charge,Fintype.sum_option,splitTail,splitHead]
  ring

theorem split_lift_charge {V E : Type*} [DecidableEq V] [Fintype E]
    (tail head : Option E → V) (z : Option E → Bit) (v : V) :
    charge (splitTail tail) (splitHead head) (splitLift z) (some v) =
      charge tail head z v := by
  simp [charge,Fintype.sum_option,splitTail,splitHead,splitLift]
  ring

theorem split_even_iff {V E : Type*} [DecidableEq V] [Fintype E]
    (tail head : Option E → V) (z : Option E → Bit) :
    EvenMask (splitTail tail) (splitHead head) (splitLift z) ↔
      EvenMask tail head z := by
  constructor
  · intro h v
    rw [← split_lift_charge tail head z v]
    exact h (some v)
  · intro h v
    cases v with
    | none => rw [split_vertex_balance]; simp [splitLift]
    | some v => rw [split_lift_charge]; exact h v

theorem split_even_decompose {V E : Type*} [DecidableEq V] [Fintype E]
    (tail head : Option E → V) (z : Option (Option E) → Bit)
    (hz : EvenMask (splitTail tail) (splitHead head) z) :
    ∃ x : Option E → Bit, EvenMask tail head x ∧ splitLift x=z := by
  have h := hz none
  rw [split_vertex_balance] at h
  have he := sub_eq_zero.mp h
  let x : Option E → Bit := fun e => z (some e)
  have hx : splitLift x=z := by
    funext e
    cases e with
    | none => exact he
    | some e => rfl
  exact ⟨x,(split_even_iff tail head x).mp (hx.symm ▸ hz),hx⟩

/-- Dual adjacency with a selectable set of edge IDs. -/
def DualStep {F E : Type*} (l r : E → F) (keep : E → Prop) (a b : F) : Prop :=
  ∃ e, keep e ∧ ((l e=a ∧ r e=b) ∨ (l e=b ∧ r e=a))

def DualReach {F E : Type*} (l r : E → F) (keep : E → Prop) :=
  Relation.ReflTransGen (DualStep l r keep)

def boundary {F E : Type*} (l r : E → F) (x : F → Bit) (e : E) : Bit :=
  x (l e)-x (r e)

theorem dual_constant {F E : Type*} (l r : E → F) (keep : E → Prop)
    (x : F → Bit) (h : ∀ e, keep e → boundary l r x e=0)
    {a b : F} (hab : DualReach l r keep a b) : x a=x b := by
  induction hab with
  | refl => rfl
  | tail _ hstep ih =>
    obtain ⟨e,he,hh⟩ := hstep
    have hxy := sub_eq_zero.mp (h e he)
    rcases hh with ⟨hl,hr⟩ | ⟨hl,hr⟩
    · rw [hl,hr] at hxy
      exact ih.trans hxy
    · rw [hl,hr] at hxy
      exact ih.trans hxy.symm

/-- Fixing the exterior bit is essential to uniqueness. -/
theorem boundary_injective_anchored {F E : Type*} (l r : E → F) (o : F)
    (hconn : ∀ f, DualReach l r (fun _ => True) o f)
    (x y : F → Bit) (hx : x o=0) (hy : y o=0)
    (he : boundary l r x=boundary l r y) : x=y := by
  let d : F → Bit := fun f => x f-y f
  have hd : ∀ e, True → boundary l r d e=0 := by
    intro e _
    have h := congrFun he e
    unfold boundary at h ⊢
    dsimp [d]
    linear_combination h
  funext f
  have h := dual_constant l r (fun _ => True) d hd (hconn f)
  dsimp [d] at h
  rw [hx,hy,sub_zero] at h
  exact sub_eq_zero.mp h.symm

def ownerBit {F K : Type*} [DecidableEq K] (label : F → K) (i : K)
    (f : F) : Bit := if label f=i then 1 else 0

/-- B8 minimal-support theorem: both owner and complement dual
reachability, plus representation of even masks by faces, imply
every even submask of an owner boundary is empty or the whole boundary.
Here z is already represented by x; mesh parity completeness supplies x. -/
theorem owner_boundary_minimal {F E K : Type*} [DecidableEq K]
    (l r : E → F) (label : F → K) (i : K) (o a : F)
    (_ho : label o≠i) (_ha : label a=i)
    (hin : ∀ f, label f=i →
      DualReach l r (fun e => label (l e)=i ∧ label (r e)=i) a f)
    (hout : ∀ f, label f≠i →
      DualReach l r (fun e => label (l e)≠i ∧ label (r e)≠i) o f)
    (x : F → Bit) (hx : x o=0)
    (hsub : ∀ e, boundary l r (ownerBit label i) e=0 → boundary l r x e=0) :
    boundary l r x=0 ∨ boundary l r x=boundary l r (ownerBit label i) := by
  have hI : ∀ e, label (l e)=i ∧ label (r e)=i → boundary l r x e=0 := by
    intro e h
    apply hsub
    simp [boundary,ownerBit,h.1,h.2]
  have hO : ∀ e, label (l e)≠i ∧ label (r e)≠i → boundary l r x e=0 := by
    intro e h
    apply hsub
    simp [boundary,ownerBit,h.1,h.2]
  have hform : ∀ f, x f=if label f=i then x a else 0 := by
    intro f
    by_cases hf : label f=i
    · simpa [hf] using (dual_constant l r _ x hI (hin f hf)).symm
    · have h := dual_constant l r _ x hO (hout f hf)
      simpa [hf,hx] using h.symm
  have hbit : ∀ v : Bit, v=0 ∨ v=1 := by decide
  rcases hbit (x a) with hz|h1
  · left
    funext e
    unfold boundary
    rw [hform (l e),hform (r e),hz]
    simp
  · right
    have he : x=ownerBit label i := by
      funext f
      rw [hform f,h1]
      rfl
    rw [he]

/-- Cut masks represented by faces are constant on each owner if
the mask vanishes on every same-owner edge. This is the surjective
direction of the cut-mask/owner-bit equivalence. -/
theorem cut_mask_factors {F E K : Type*}
    (l r : E → F) (label : F → K)
    (rep : K → F) (_hrep : ∀ i,label (rep i)=i)
    (hin : ∀ f, DualReach l r (fun e => label (l e)=label (r e)) (rep (label f)) f)
    (x : F → Bit)
    (hzero : ∀ e, label (l e)=label (r e) → boundary l r x e=0) :
    ∃ y : K → Bit, x=y ∘ label ∧ ∀ i,y i=x (rep i) := by
  refine ⟨fun i => x (rep i),?_,fun _ => rfl⟩
  funext f
  exact (dual_constant l r _ x hzero (hin f)).symm

#print axioms charge_sub
#print axioms charge_mul
#print axioms chord_zero_iff
#print axioms chord_decompose
#print axioms split_vertex_balance
#print axioms split_lift_charge
#print axioms split_even_iff
#print axioms split_even_decompose
#print axioms dual_constant
#print axioms boundary_injective_anchored
#print axioms owner_boundary_minimal
#print axioms cut_mask_factors
end DudeneyReflections.E.Round9
