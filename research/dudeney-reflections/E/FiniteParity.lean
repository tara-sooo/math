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
  have he (v : V) : charge (chordEnd tail a) (chordEnd head b) (zeroExtend z) v =
      charge tail head z v := by
    unfold charge
    rw [Fintype.sum_option]
    change ((if b=v then (0:Bit) else 0)-(if a=v then (0:Bit) else 0)) +
      (∑ e, ((if head e=v then z e else 0)-(if tail e=v then z e else 0))) = _
    by_cases hb : b=v <;> by_cases ha : a=v <;> simp [hb,ha]
  simp only [EvenMask,he]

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

theorem split_lift_charge {V E : Type*} [DecidableEq V] [Fintype E]
    (tail head : Option E → V) (z : Option E → Bit) (v : V) :
    charge (splitTail tail) (splitHead head) (splitLift z) (some v) =
      charge tail head z v := by
  simp [charge,Fintype.sum_option,splitTail,splitHead,splitLift]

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

/-- Linear charge map on the actual edge occurrence space. -/
theorem charge_add {V E : Type*} [DecidableEq V] [Fintype E]
    (tail head : E → V) (x y : E → Bit) (v : V) :
    charge tail head (fun e => x e+y e) v =
      charge tail head x v+charge tail head y v := by
  unfold charge
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro e _
  split_ifs <;> ring

theorem charge_zero {V E : Type*} [DecidableEq V] [Fintype E]
    (tail head : E → V) (v : V) : charge tail head 0 v=0 := by
  simp [charge]

theorem charge_one_edge {V E : Type*} [DecidableEq V] [DecidableEq E] [Fintype E]
    (tail head : E → V) (e : E) (v : V) :
    charge tail head (fun i => if i=e then 1 else 0) v =
      (if head e=v then 1 else 0)-(if tail e=v then 1 else 0) := by
  unfold charge
  rw [Finset.sum_eq_single e]
  · simp
  · intro i _ hi
    simp [hi]
  · simp

theorem sum_charge_zero {V E : Type*} [DecidableEq V] [Fintype V] [Fintype E]
    (tail head : E → V) (z : E → Bit) : ∑ v, charge tail head z v=0 := by
  unfold charge
  rw [Finset.sum_comm]
  simp [Finset.sum_sub_distrib,eq_comm]

/-- A primal path transports one unit from its start to its end.
Edge repetitions are harmless: their coefficients are taken mod 2. -/
theorem path_charge {V E : Type*} [DecidableEq V] [Fintype E]
    (tail head : E → V) (a b : V)
    (h : DualReach tail head (fun _ => True) a b) :
    ∃ z : E → Bit, ∀ v, charge tail head z v =
      (if b=v then 1 else 0)-(if a=v then 1 else 0) := by
  classical
  induction h with
  | refl => exact ⟨0,fun v => by rw [charge_zero]; simp⟩
  | tail _ hbc ih =>
    obtain ⟨z,hz⟩ := ih
    obtain ⟨e,_,he⟩ := hbc
    rcases he with ⟨ht,hh⟩ | ⟨ht,hh⟩
    · refine ⟨fun i => z i+(if i=e then 1 else 0),?_⟩
      intro v
      rw [charge_add,hz,charge_one_edge,ht,hh]
      ring
    · refine ⟨fun i => z i-(if i=e then 1 else 0),?_⟩
      intro v
      rw [charge_sub,hz,charge_one_edge,ht,hh]
      ring

/-- Only one vertex equation is redundant. Removing a fixed root
leaves a surjective incidence map whenever the primal graph is connected. -/
def reducedCharge {V E : Type*} [DecidableEq V] [Fintype E]
    (tail head : E → V) (o : V) :
    (E → Bit) →ₗ[Bit] ({v : V // v≠o} → Bit) where
  toFun z v := charge tail head z v.1
  map_add' x y := by
    funext v
    exact charge_add tail head x y v.1
  map_smul' a x := by
    funext v
    exact charge_mul tail head x a v.1

theorem reducedCharge_surjective {V E : Type*} [DecidableEq V] [Fintype V] [Fintype E]
    (tail head : E → V) (o : V)
    (hconn : ∀ v, DualReach tail head (fun _ => True) o v) :
    Function.Surjective (reducedCharge tail head o) := by
  classical
  let L := reducedCharge tail head o
  have hp : ∀ u : {v : V // v≠o}, ∃ z : E → Bit,
      L z = fun v => if u=v then 1 else 0 := by
    intro u
    obtain ⟨z,hz⟩ := path_charge tail head o u.1 (hconn u.1)
    refine ⟨z,?_⟩
    funext v
    change charge tail head z v.1=_
    rw [hz,if_neg (Ne.symm v.2),sub_zero]
    have he : (u.1=v.1) ↔ u=v := Subtype.ext_iff.symm
    simp only [he]
  choose p hp using hp
  intro y
  refine ⟨∑ u, y u • p u,?_⟩
  change L _=_
  rw [map_sum]
  simp only [map_smul,hp]
  funext v
  rw [Finset.sum_apply]
  simp only [Pi.smul_apply,smul_eq_mul]
  rw [Finset.sum_eq_single v]
  · simp
  · intro u _ hu
    simp [hu]
  · simp

theorem reduced_ker_iff {V E : Type*} [DecidableEq V] [Fintype V] [Fintype E]
    (tail head : E → V) (o : V) (z : E → Bit) :
    z ∈ LinearMap.ker (reducedCharge tail head o) ↔ EvenMask tail head z := by
  classical
  constructor
  · intro hz
    have hz' := LinearMap.mem_ker.mp hz
    have hn : ∀ v : V, v≠o → charge tail head z v=0 := by
      intro v hv
      exact congrFun hz' ⟨v,hv⟩
    intro v
    by_cases h : v=o
    · subst v
      have hs := sum_charge_zero tail head z
      rw [Finset.sum_eq_single o] at hs
      · exact hs
      · intro v _ hv
        exact hn v hv
      · simp
    · exact hn v h
  · intro hz
    apply LinearMap.mem_ker.mpr
    funext v
    exact hz v.1

/-- Rank formula for the cycle space of any connected finite graph
with distinct edge IDs. In particular no spanning tree construction
or planar Euler theorem is needed. -/
theorem cycle_space_rank {V E : Type*} [DecidableEq V] [Fintype V] [Fintype E]
    (tail head : E → V) (o : V)
    (hconn : ∀ v, DualReach tail head (fun _ => True) o v) :
    Module.finrank Bit (LinearMap.ker (reducedCharge tail head o))+
      Fintype.card V=Fintype.card E+1 := by
  classical
  let L := reducedCharge tail head o
  have hs : Function.Surjective L := reducedCharge_surjective tail head o hconn
  have hr := L.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hs, finrank_top,
    Module.finrank_fintype_fun_eq_card, Module.finrank_fintype_fun_eq_card] at hr
  have hv : Fintype.card {v : V // v≠o}=Fintype.card V-1 := by
    rw [Fintype.card_subtype_compl (fun v : V => v=o), Fintype.card_subtype_eq]
  rw [hv] at hr
  have hpos : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨o⟩
  change Module.finrank Bit (LinearMap.ker L)+Fintype.card V=_
  omega

def faceExtend {F : Type*} (x : F → Bit) : Option F → Bit := fun f => f.elim 0 x

/-- The boundary map of a finite mesh with exterior bit fixed to zero.
The local fact that cell boundaries are even is its only parity premise. -/
def meshBoundaryMap {V E F : Type*} [DecidableEq V] [Fintype E] [Fintype V]
    (tail head : E → V) (o : V) (l r : E → Option F)
    (heven : ∀ x : F → Bit, EvenMask tail head (boundary l r (faceExtend x))) :
    (F → Bit) →ₗ[Bit] LinearMap.ker (reducedCharge tail head o) where
  toFun x := ⟨boundary l r (faceExtend x),
    (reduced_ker_iff tail head o _).mpr (heven x)⟩
  map_add' x y := by
    apply Subtype.ext
    funext e
    change boundary l r (faceExtend (x+y)) e =
      boundary l r (faceExtend x) e+boundary l r (faceExtend y) e
    cases hl : l e <;> cases hr : r e <;> simp [boundary,faceExtend,hl,hr] <;> ring
  map_smul' a x := by
    apply Subtype.ext
    funext e
    change boundary l r (faceExtend (a • x)) e = a*boundary l r (faceExtend x) e
    cases hl : l e <;> cases hr : r e <;> simp [boundary,faceExtend,hl,hr,smul_eq_mul]
    ring

theorem meshBoundary_injective {V E F : Type*} [DecidableEq V] [Fintype E] [Fintype V]
    (tail head : E → V) (o : V) (l r : E → Option F)
    (heven : ∀ x : F → Bit, EvenMask tail head (boundary l r (faceExtend x)))
    (hdual : ∀ f, DualReach l r (fun _ => True) none f) :
    Function.Injective (meshBoundaryMap tail head o l r heven) := by
  intro x y h
  have he : boundary l r (faceExtend x)=boundary l r (faceExtend y) :=
    congrArg Subtype.val h
  have hh := boundary_injective_anchored l r none hdual (faceExtend x) (faceExtend y) rfl rfl he
  funext f
  exact congrFun hh (some f)

/-- Finite mesh theorem: actual Euler count and primal/dual
connectivity imply every even edge mask is a unique face boundary.
The primal rank formula above supplies the dimension, not an axiom. -/
theorem mesh_boundary_complete {V E F : Type*} [DecidableEq V]
    [Fintype V] [Fintype E] [Fintype F]
    (tail head : E → V) (o : V) (l r : E → Option F)
    (hprimal : ∀ v, DualReach tail head (fun _ => True) o v)
    (hdual : ∀ f, DualReach l r (fun _ => True) none f)
    (heuler : Fintype.card E+1=Fintype.card V+Fintype.card F)
    (heven : ∀ x : F → Bit, EvenMask tail head (boundary l r (faceExtend x)))
    (z : E → Bit) (hz : EvenMask tail head z) :
    ∃! x : F → Bit, boundary l r (faceExtend x)=z := by
  let L := meshBoundaryMap tail head o l r heven
  have hi : Function.Injective L := meshBoundary_injective tail head o l r heven hdual
  have hdim := cycle_space_rank tail head o hprimal
  have hd : Module.finrank Bit (F → Bit)=Module.finrank Bit (LinearMap.ker (reducedCharge tail head o)) := by
    rw [Module.finrank_fintype_fun_eq_card]
    omega
  have hs : Function.Surjective L :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hd).mp hi
  let zz : LinearMap.ker (reducedCharge tail head o) :=
    ⟨z,(reduced_ker_iff tail head o z).mpr hz⟩
  obtain ⟨x,hx⟩ := hs zz
  refine ⟨x,congrArg Subtype.val hx,?_⟩
  intro y hy
  apply hi
  apply Subtype.ext
  exact hy.trans (congrArg Subtype.val hx).symm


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
#print axioms charge_add
#print axioms charge_zero
#print axioms charge_one_edge
#print axioms sum_charge_zero
#print axioms path_charge
#print axioms reducedCharge_surjective
#print axioms reduced_ker_iff
#print axioms cycle_space_rank
#print axioms meshBoundary_injective
#print axioms mesh_boundary_complete
/-! Round 10: actual cut-edge subtype and owner quotient of the mesh.
The cut vertices are represented by an injective embedding into the
physical mesh vertices; every retained edge has its actual endpoints. -/
def extendCut {E : Type*} (keep : E → Prop) [DecidablePred keep]
    (z : {e // keep e} → Bit) (e : E) : Bit :=
  if h : keep e then z ⟨e,h⟩ else 0

theorem extendCut_apply {E : Type*} (keep : E → Prop) [DecidablePred keep]
    (z : {e // keep e} → Bit) (e : {e // keep e}) :
    extendCut keep z e.1=z e := by
  simp [extendCut,e.2]

theorem extendCut_charge {V W E : Type*} [DecidableEq V] [DecidableEq W] [Fintype E]
    (keep : E → Prop) [DecidablePred keep]
    (tail head : E → V) (ct ch : {e // keep e} → W)
    (emb : W → V) (hemb : Function.Injective emb)
    (ht : ∀ e,emb (ct e)=tail e.1) (hh : ∀ e,emb (ch e)=head e.1)
    (z : {e // keep e} → Bit) (w : W) :
    charge tail head (extendCut keep z) (emb w)=charge ct ch z w := by
  unfold charge
  rw [← Fintype.sum_subtype_add_sum_subtype keep]
  have hz : (∑ e : {e // ¬keep e}, ((if head e.1=emb w then extendCut keep z e.1 else 0) -
      (if tail e.1=emb w then extendCut keep z e.1 else 0)))=0 := by
    apply Finset.sum_eq_zero
    intro e _
    have h := e.2
    by_cases a : head e.1=emb w <;> by_cases b : tail e.1=emb w <;>
      simp [extendCut,h,a,b]
  rw [hz,add_zero]
  apply Finset.sum_congr rfl
  intro e _
  rw [extendCut_apply,← ht e,← hh e]
  simp only [hemb.eq_iff]

theorem extendCut_even_iff {V W E : Type*} [DecidableEq V] [DecidableEq W] [Fintype E]
    (keep : E → Prop) [DecidablePred keep]
    (tail head : E → V) (ct ch : {e // keep e} → W)
    (emb : W → V) (hemb : Function.Injective emb)
    (ht : ∀ e,emb (ct e)=tail e.1) (hh : ∀ e,emb (ch e)=head e.1)
    (z : {e // keep e} → Bit) :
    EvenMask tail head (extendCut keep z) ↔ EvenMask ct ch z := by
  constructor
  · intro h w
    rw [← extendCut_charge keep tail head ct ch emb hemb ht hh z w]
    exact h (emb w)
  · intro h v
    by_cases hv : ∃ w,emb w=v
    · obtain ⟨w,rfl⟩ := hv
      rw [extendCut_charge keep tail head ct ch emb hemb ht hh]
      exact h w
    · unfold charge
      apply Finset.sum_eq_zero
      intro e _
      by_cases he : keep e
      · have ht' : tail e≠v := fun h' => hv ⟨ct ⟨e,he⟩,(ht ⟨e,he⟩).trans h'⟩
        have hh' : head e≠v := fun h' => hv ⟨ch ⟨e,he⟩,(hh ⟨e,he⟩).trans h'⟩
        simp [ht',hh']
      · by_cases h1 : head e=v <;> by_cases h2 : tail e=v <;> simp [extendCut,he,h1,h2]

theorem extendCut_owner_boundary {F E K : Type*} [DecidableEq K]
    (l r : E → F) (label : F → K) (y : K → Bit) :
    extendCut (fun e => label (l e)≠label (r e))
      (fun e => boundary l r (y ∘ label) e.1)=boundary l r (y ∘ label) := by
  funext e
  by_cases h : label (l e)=label (r e)
  · simp [extendCut,boundary,h]
  · simp [extendCut,h]

theorem owner_boundary_nonzero {F E K : Type*} [DecidableEq K]
    (l r : E → F) (label : F → K) (i : K) (o a : F)
    (ho : label o≠i) (ha : label a=i)
    (hconn : DualReach l r (fun _ => True) o a) :
    boundary l r (ownerBit label i)≠0 := by
  intro h
  have h' : ∀ e,True → boundary l r (ownerBit label i) e=0 :=
    fun e _ => congrFun h e
  have hc := dual_constant l r _ (ownerBit label i) h' hconn
  simp [ownerBit,ho,ha] at hc

/-- Every actual even submask of an owner boundary is represented by
the full mesh, and hence is either zero or the owner boundary. -/
theorem owner_even_mask_minimal {V E F K : Type*} [DecidableEq V]
    [Fintype E] [DecidableEq K] (tail head : E → V)
    (l r : E → Option F) (label : Option F → K) (i : K) (a : Option F)
    (ho : label none≠i) (ha : label a=i)
    (hin : ∀ f, label f=i →
      DualReach l r (fun e => label (l e)=i ∧ label (r e)=i) a f)
    (hout : ∀ f, label f≠i →
      DualReach l r (fun e => label (l e)≠i ∧ label (r e)≠i) none f)
    (hcomplete : ∀ z, EvenMask tail head z → ∃ x : F → Bit, boundary l r (faceExtend x)=z)
    (z : E → Bit) (hz : EvenMask tail head z)
    (hsub : ∀ e, boundary l r (ownerBit label i) e=0 → z e=0) :
    z=0 ∨ z=boundary l r (ownerBit label i) := by
  obtain ⟨x,hx⟩ := hcomplete z hz
  rw [← hx] at hsub ⊢
  exact owner_boundary_minimal l r label i none a ho ha hin hout (faceExtend x) rfl hsub

/-- Cut-only Euler law, without any planar Euler axiom for the cut graph.
Full mesh parity completeness, actual retained endpoints, owner dual
connectivity and cut primal connectivity imply exactly k bounded owners
in its cycle-space rank. Unused mesh vertices are not counted. -/
theorem cut_owner_euler {V W E F K : Type*} [DecidableEq V] [DecidableEq W]
    [DecidableEq K] [Fintype W] [Fintype E] [Fintype K]
    (tail head : E → V) (l r : E → Option F)
    (label : Option F → Option K) (rep : Option K → Option F)
    (hlabel : label none=none) (hrep : ∀ i,label (rep i)=i) (hrep0 : rep none=none)
    (hdual : ∀ f,DualReach l r (fun _ => True) none f)
    (hin : ∀ f,DualReach l r (fun e => label (l e)=label (r e)) (rep (label f)) f)
    (heven : ∀ x : F → Bit,EvenMask tail head (boundary l r (faceExtend x)))
    (hcomplete : ∀ z,EvenMask tail head z → ∃ x : F → Bit,boundary l r (faceExtend x)=z)
    (ct ch : {e : E // label (l e)≠label (r e)} → W)
    (emb : W → V) (hemb : Function.Injective emb)
    (ht : ∀ e,emb (ct e)=tail e.1) (hh : ∀ e,emb (ch e)=head e.1)
    (o : W) (hconn : ∀ v,DualReach ct ch (fun _ => True) o v) :
    Fintype.card {e : E // label (l e)≠label (r e)}+1=Fintype.card W+Fintype.card K := by
  classical
  let keep : E → Prop := fun e => label (l e)≠label (r e)
  let cl : {e // keep e} → Option K := fun e => label (l e.1)
  let cr : {e // keep e} → Option K := fun e => label (r e.1)
  have hanchor (y : K → Bit) : faceExtend (fun f : F => faceExtend y (label (some f))) =
      faceExtend y ∘ label := by
    funext f
    cases f with
    | none => simp [faceExtend,hlabel]
    | some f => rfl
  have hext (y : K → Bit) : extendCut keep (boundary cl cr (faceExtend y)) =
      boundary l r (faceExtend y ∘ label) :=
    extendCut_owner_boundary l r label (faceExtend y)
  have hcutEven (y : K → Bit) : EvenMask ct ch (boundary cl cr (faceExtend y)) := by
    apply (extendCut_even_iff keep tail head ct ch emb hemb ht hh _).mp
    rw [hext,← hanchor]
    exact heven _
  let L := meshBoundaryMap ct ch o cl cr hcutEven
  have hi : Function.Injective L := by
    intro x y h
    have hxy : boundary cl cr (faceExtend x)=boundary cl cr (faceExtend y) :=
      congrArg Subtype.val h
    have he := congrArg (extendCut keep) hxy
    simp only [hext] at he
    have hzero (z : K → Bit) : (faceExtend z ∘ label) none=0 := by simp [faceExtend,hlabel]
    have heq := boundary_injective_anchored l r none hdual _ _ (hzero x) (hzero y) he
    funext k
    have hk := congrFun heq (rep (some k))
    simpa [Function.comp_def,hrep,faceExtend] using hk
  have hs : Function.Surjective L := by
    intro z
    have hz := (reduced_ker_iff ct ch o z.1).mp z.2
    have hfull := (extendCut_even_iff keep tail head ct ch emb hemb ht hh z.1).mpr hz
    obtain ⟨x,hx⟩ := hcomplete _ hfull
    have hzero : ∀ e,label (l e)=label (r e) → boundary l r (faceExtend x) e=0 := by
      intro e he
      rw [hx]
      simp [extendCut,keep,he]
    obtain ⟨y,hy,hyrep⟩ := cut_mask_factors l r label rep hrep hin (faceExtend x) hzero
    have hy0 : y none=0 := by rw [hyrep,hrep0]; rfl
    let yy : K → Bit := fun k => y (some k)
    have hyy : faceExtend yy=y := by
      funext a
      cases a with
      | none => exact hy0.symm
      | some a => rfl
    refine ⟨yy,?_⟩
    apply Subtype.ext
    funext e
    have h := congrFun hx e.1
    rw [extendCut_apply] at h
    change boundary l r (faceExtend yy ∘ label) e.1=z.1 e
    rw [hyy,← hy]
    exact h
  have hdim := (LinearEquiv.ofBijective L ⟨hi,hs⟩).finrank_eq
  rw [Module.finrank_fintype_fun_eq_card] at hdim
  have hrank := cycle_space_rank ct ch o hconn
  omega

#print axioms extendCut_apply
#print axioms extendCut_charge
#print axioms extendCut_even_iff
#print axioms extendCut_owner_boundary
#print axioms owner_boundary_nonzero
#print axioms owner_even_mask_minimal
#print axioms cut_owner_euler

/-! Round 11: B10.G1/F36 minimal-support boundary theorem.
All edges remain occurrences; even parallel edges are distinct. -/

theorem reach_edge {V E : Type*} (tail head : E → V) (keep : E → Prop)
    (e : E) (he : keep e) :
    DualReach tail head keep (tail e) (head e) :=
  Relation.ReflTransGen.single ⟨e,he,Or.inl ⟨rfl,rfl⟩⟩

theorem reach_symm {V E : Type*} (tail head : E → V) (keep : E → Prop)
    {a b : V} (h : DualReach tail head keep a b) :
    DualReach tail head keep b a := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hstep ih =>
    obtain ⟨e,he,h⟩ := hstep
    exact (Relation.ReflTransGen.single (show DualStep tail head keep _ _ from
      ⟨e,he,h.elim Or.inr Or.inl⟩)).trans ih

theorem reach_mono {V E : Type*} (tail head : E → V) (p q : E → Prop)
    (hsub : ∀ e,p e → q e) {a b : V} (h : DualReach tail head p a b) :
    DualReach tail head q a b := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hstep ih =>
    obtain ⟨e,he,hh⟩ := hstep
    exact ih.tail ⟨e,hsub e he,hh⟩

open scoped Classical in
/-- Restrict an even all-one mask to a reachable component. -/
theorem component_one_even {V E : Type*} [DecidableEq V] [Fintype E]
    (tail head : E → V) (o : V) (hall : EvenMask tail head (fun _ => 1)) :
    EvenMask tail head (fun e => if DualReach tail head (fun _ => True) o (tail e)
      then 1 else 0) := by
  classical
  have hiff (e : E) : DualReach tail head (fun _ => True) o (tail e) ↔
      DualReach tail head (fun _ => True) o (head e) := by
    have he := reach_edge tail head (fun _ => True) e trivial
    exact ⟨fun h => h.trans he,fun h => h.trans (reach_symm tail head _ he)⟩
  intro v
  by_cases hv : DualReach tail head (fun _ => True) o v
  · rw [← hall v]
    unfold charge
    apply Finset.sum_congr rfl
    intro e _
    by_cases ht : tail e=v
    · simp [ht,hv]
    · by_cases hh : head e=v
      · have hr : DualReach tail head (fun _ => True) o (tail e) := (hiff e).mpr (by simpa only [hh] using hv)
        simp [ht,hh,hr]
      · simp [ht,hh]
  · unfold charge
    apply Finset.sum_eq_zero
    intro e _
    by_cases ht : tail e=v
    · simp [ht,hv]
    · by_cases hh : head e=v
      · have hr : ¬ DualReach tail head (fun _ => True) o (tail e) :=
          fun h => hv (hh ▸ (hiff e).mp h)
        simp [ht,hh,hr]
      · simp [ht,hh]

theorem minimal_one_connected {V E : Type*} [DecidableEq V] [Fintype E]
    (tail head : E → V) (e0 : E)
    (hinc : ∀ v,∃ e,tail e=v ∨ head e=v)
    (hall : EvenMask tail head (fun _ => 1))
    (hmin : ∀ z,EvenMask tail head z → z=0 ∨ z=(fun _ => 1)) :
    ∀ v,DualReach tail head (fun _ => True) (tail e0) v := by
  classical
  let z : E → Bit := fun e => if DualReach tail head (fun _ => True) (tail e0) (tail e)
    then 1 else 0
  have hz := component_one_even tail head (tail e0) hall
  change EvenMask tail head z at hz
  have hn : z ≠ 0 := by
    intro h
    have he := congrFun h e0
    have hr : DualReach tail head (fun _ => True) (tail e0) (tail e0) := Relation.ReflTransGen.refl
    simp [z,hr] at he
  have heq := (hmin z hz).resolve_left hn
  have hr (e : E) : DualReach tail head (fun _ => True) (tail e0) (tail e) := by
    have h := congrFun heq e
    by_contra hn'
    simp [z,hn'] at h
  intro v
  obtain ⟨e,he|he⟩ := hinc v
  · exact he ▸ hr e
  · exact he ▸ (hr e).trans (reach_edge tail head (fun _ => True) e trivial)

def incidenceDegree {V E : Type*} [DecidableEq V] [Fintype E]
    (tail head : E → V) (v : V) : ℕ :=
  (Finset.univ.filter (fun e => tail e=v)).card+
    (Finset.univ.filter (fun e => head e=v)).card

theorem incidence_handshake {V E : Type*} [DecidableEq V] [Fintype V] [Fintype E]
    (tail head : E → V) :
    (∑ v,incidenceDegree tail head v)=2*Fintype.card E := by
  have hf (f : E → V) : (∑ v, (Finset.univ.filter fun e => f e=v).card)=Fintype.card E := by
    simpa only [Finset.sum_const,Nat.nsmul_eq_mul,mul_one,Finset.card_univ] using
      (Finset.sum_fiberwise Finset.univ f (fun _ => (1:ℕ)))
  unfold incidenceDegree
  rw [Finset.sum_add_distrib,hf,hf]
  omega

theorem even_one_degree {V E : Type*} [DecidableEq V] [Fintype E]
    (tail head : E → V) (hall : EvenMask tail head (fun _ => 1)) (v : V) :
    Even (incidenceDegree tail head v) := by
  have h := hall v
  unfold charge at h
  rw [Finset.sum_sub_distrib] at h
  have hf (f : E → V) :
      (∑ e : E, if f e=v then (1:Bit) else 0) =
        ((Finset.univ.filter fun e => f e=v).card:Bit) := by
    rw [← Finset.sum_filter]
    simp
  rw [hf,hf] at h
  have he : ((incidenceDegree tail head v : ℕ):Bit)=0 := by
    unfold incidenceDegree
    push_cast
    have hc := sub_eq_zero.mp h
    rw [hc]
    rw [← two_mul,show (2:Bit)=0 by decide,zero_mul]
  exact ZMod.natCast_eq_zero_iff_even.mp he

theorem positive_degree {V E : Type*} [DecidableEq V] [Fintype E]
    (tail head : E → V) (v : V) (h : ∃ e,tail e=v ∨ head e=v) :
    0 < incidenceDegree tail head v := by
  obtain ⟨e,he|he⟩ := h
  · have hh : 0 < (Finset.univ.filter fun a => tail a=v).card :=
      Finset.card_pos.mpr ⟨e,by simp [he]⟩
    unfold incidenceDegree
    omega
  · have hh : 0 < (Finset.univ.filter fun a => head a=v).card :=
      Finset.card_pos.mpr ⟨e,by simp [he]⟩
    unfold incidenceDegree
    omega

theorem minimal_one_rank {V E : Type*} [DecidableEq V] [Fintype V] [Fintype E]
    (tail head : E → V) (o : V) (e0 : E)
    (hall : EvenMask tail head (fun _ => 1))
    (hmin : ∀ z,EvenMask tail head z → z=0 ∨ z=(fun _ => 1)) :
    Module.finrank Bit (LinearMap.ker (reducedCharge tail head o))=1 := by
  let L := reducedCharge tail head o
  let u : LinearMap.ker L := ⟨fun _ => 1,(reduced_ker_iff tail head o _).mpr hall⟩
  let M : Bit →ₗ[Bit] LinearMap.ker L :=
    { toFun := fun a => a • u
      map_add' := fun a b => add_smul a b u
      map_smul' := fun a b => mul_smul a b u }
  have hi : Function.Injective M := by
    intro a b he
    have h := congrArg (fun z : LinearMap.ker L => z.1 e0) he
    change a*1=b*1 at h
    simpa using h
  have hs : Function.Surjective M := by
    intro z
    rcases hmin z.1 ((reduced_ker_iff tail head o _).mp z.2) with h|h
    · refine ⟨0,?_⟩
      apply Subtype.ext
      simpa [M] using h.symm
    · refine ⟨1,?_⟩
      apply Subtype.ext
      simpa [M,u] using h.symm
  have h := (LinearEquiv.ofBijective M ⟨hi,hs⟩).finrank_eq
  rw [CommSemiring.finrank_self] at h
  exact h.symm

theorem minimal_one_degree_two {V E : Type*} [DecidableEq V] [Fintype V] [Fintype E]
    (tail head : E → V) (e0 : E)
    (hinc : ∀ v,∃ e,tail e=v ∨ head e=v)
    (hall : EvenMask tail head (fun _ => 1))
    (hmin : ∀ z,EvenMask tail head z → z=0 ∨ z=(fun _ => 1)) :
    ∀ v,incidenceDegree tail head v=2 := by
  classical
  have hconn := minimal_one_connected tail head e0 hinc hall hmin
  have hr := cycle_space_rank tail head (tail e0) hconn
  rw [minimal_one_rank tail head (tail e0) e0 hall hmin] at hr
  have hl (v : V) : 2 ≤ incidenceDegree tail head v := by
    obtain ⟨j,hj⟩ := even_one_degree tail head hall v
    have hp := positive_degree tail head v (hinc v)
    omega
  have hh := incidence_handshake tail head
  intro v
  by_contra hn
  have hlt : 2 < incidenceDegree tail head v := by have h := hl v; omega
  have hsum : (∑ _ : V, (2:ℕ)) < ∑ w,incidenceDegree tail head w :=
    Finset.sum_lt_sum (fun w _ => hl w) ⟨v,Finset.mem_univ _,hlt⟩
  simp only [Finset.sum_const,Finset.card_univ,Nat.nsmul_eq_mul] at hsum
  omega

/-- The exact restriction of a minimal full mask to its actual support
has the all-one minimality property, not a separate assumed cycle. -/
theorem minimal_mask_restriction {V W E : Type*} [DecidableEq V] [DecidableEq W] [Fintype E]
    (z : E → Bit) (tail head : E → V)
    (ct ch : {e // z e=1} → W) (emb : W → V) (hemb : Function.Injective emb)
    (ht : ∀ e,emb (ct e)=tail e.1) (hh : ∀ e,emb (ch e)=head e.1)
    (hz : EvenMask tail head z)
    (hmin : ∀ w,EvenMask tail head w → (∀ e,z e=0 → w e=0) → w=0 ∨ w=z) :
    EvenMask ct ch (fun _ => 1) ∧
      (∀ w,EvenMask ct ch w → w=0 ∨ w=(fun _ => 1)) := by
  classical
  have hbit : ∀ b : Bit,b=0 ∨ b=1 := by decide
  have he : extendCut (fun e => z e=1) (fun _ => 1)=z := by
    funext e
    rcases hbit (z e) with h|h <;> simp [extendCut,h]
  constructor
  · apply (extendCut_even_iff (fun e => z e=1) tail head ct ch emb hemb ht hh _).mp
    rw [he]
    exact hz
  · intro w hw
    have hfull := (extendCut_even_iff (fun e => z e=1) tail head ct ch emb hemb ht hh w).mpr hw
    have hsub (e : E) (he' : z e=0) : extendCut (fun e => z e=1) w e=0 := by
      simp [extendCut,he']
    rcases hmin _ hfull hsub with h|h
    · left
      funext e
      have hh' := congrFun h e.1
      rw [extendCut_apply] at hh'
      exact hh'
    · right
      funext e
      have hh' := congrFun h e.1
      rw [extendCut_apply] at hh'
      exact hh'.trans e.2

#print axioms reach_edge
#print axioms reach_symm
#print axioms reach_mono
#print axioms component_one_even
#print axioms minimal_one_connected
#print axioms incidence_handshake
#print axioms even_one_degree
#print axioms positive_degree
#print axioms minimal_one_rank
#print axioms minimal_one_degree_two
#print axioms minimal_mask_restriction

/-- Every owner boundary support is connected and degree two, using
the actual support subtype, full-mesh face representation, and
restricted dual connectivity of the owner and its complement. -/
theorem owner_support_cycle {V W E F K : Type*} [DecidableEq V] [DecidableEq W]
    [Fintype W] [Fintype E] [DecidableEq K]
    (tail head : E → V) (l r : E → Option F) (label : Option F → K)
    (i : K) (a : Option F)
    (ho : label none ≠ i) (ha : label a=i)
    (hdual : DualReach l r (fun _ => True) none a)
    (hin : ∀ f, label f=i →
      DualReach l r (fun e => label (l e)=i ∧ label (r e)=i) a f)
    (hout : ∀ f, label f ≠ i →
      DualReach l r (fun e => label (l e) ≠ i ∧ label (r e) ≠ i) none f)
    (heven : ∀ x : F → Bit,EvenMask tail head (boundary l r (faceExtend x)))
    (hcomplete : ∀ z,EvenMask tail head z → ∃ x : F → Bit,boundary l r (faceExtend x)=z)
    (ct ch : {e // boundary l r (ownerBit label i) e=1} → W)
    (emb : W → V) (hemb : Function.Injective emb)
    (ht : ∀ e,emb (ct e)=tail e.1) (hh : ∀ e,emb (ch e)=head e.1)
    (hinc : ∀ w,∃ e,ct e=w ∨ ch e=w) :
    (∃ o : W,∀ v,DualReach ct ch (fun _ => True) o v) ∧
      ∀ v,incidenceDegree ct ch v=2 := by
  classical
  let z := boundary l r (ownerBit label i)
  have hn : z ≠ 0 := owner_boundary_nonzero l r label i none a ho ha hdual
  have hbit : ∀ b : Bit,b=0 ∨ b=1 := by decide
  have hsel : ∃ e : E,z e=1 := by
    by_contra h
    apply hn
    funext e
    exact (hbit (z e)).resolve_right (fun he => h ⟨e,he⟩)
  obtain ⟨e0,he0⟩ := hsel
  have hform : faceExtend (fun f : F => ownerBit label i (some f))=ownerBit label i := by
    funext f
    cases f with
    | none => simp [faceExtend,ownerBit,ho]
    | some f => rfl
  have hz : EvenMask tail head z := by
    unfold z
    rw [← hform]
    exact heven _
  have hmin := minimal_mask_restriction z tail head ct ch emb hemb ht hh hz
    (fun w hw hsub => owner_even_mask_minimal tail head l r label i a ho ha hin hout
      hcomplete w hw hsub)
  exact ⟨⟨ct ⟨e0,he0⟩,minimal_one_connected ct ch ⟨e0,he0⟩ hinc hmin.1 hmin.2⟩,
    minimal_one_degree_two ct ch ⟨e0,he0⟩ hinc hmin.1 hmin.2⟩

/-- Project a full mesh dual walk to the actual owner quotient.
Same-label steps disappear, different-label steps retain their edge ID. -/
theorem quotient_dual_reach {F K E : Type*} [DecidableEq K]
    (l r : E → F) (label : F → K) {a b : F}
    (h : DualReach l r (fun _ => True) a b) :
    DualReach (fun e : {e // label (l e) ≠ label (r e)} => label (l e.1))
      (fun e : {e // label (l e) ≠ label (r e)} => label (r e.1))
      (fun _ => True) (label a) (label b) := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hstep ih =>
    obtain ⟨e,_,he⟩ := hstep
    by_cases hne : label (l e) ≠ label (r e)
    · apply ih.tail
      refine ⟨⟨e,hne⟩,trivial,?_⟩
      rcases he with h|h
      · exact Or.inl ⟨congrArg label h.1,congrArg label h.2⟩
      · exact Or.inr ⟨congrArg label h.1,congrArg label h.2⟩
    · have hh := not_ne_iff.mp hne
      rcases he with ⟨hl,hr⟩|⟨hl,hr⟩
      · rw [hl,hr] at hh
        exact hh ▸ ih
      · rw [hl,hr] at hh
        exact hh.symm ▸ ih

/-- A connected quotient dual graph and connected individual boundary
supports imply primal cut connectivity. The exterior boundary is one
of these supports. All incidences refer to actual cut edge IDs. -/
theorem cut_connected_of_owner_boundaries {V E K : Type*}
    (tail head : E → V) (l r : E → K) (outside : K) (o : V)
    (hdual : ∀ i,DualReach l r (fun _ => True) outside i)
    (hinc : ∀ v,∃ e,tail e=v ∨ head e=v)
    (hbase : ∀ e,l e=outside ∨ r e=outside →
      DualReach tail head (fun _ => True) o (tail e))
    (howner : ∀ i e f,(l e=i ∨ r e=i) → (l f=i ∨ r f=i) →
      DualReach tail head (fun _ => True) (tail e) (tail f)) :
    ∀ v,DualReach tail head (fun _ => True) o v := by
  have h (i : K) : ∀ e,l e=i ∨ r e=i →
      DualReach tail head (fun _ => True) o (tail e) := by
    have hi := hdual i
    induction hi with
    | refl => exact hbase
    | tail _ hstep ih =>
      intro f hf
      obtain ⟨e,_,he⟩ := hstep
      rcases he with ⟨hl,hr⟩|⟨hl,hr⟩
      · exact (ih e (Or.inl hl)).trans (howner _ e f (Or.inr hr) hf)
      · exact (ih e (Or.inr hr)).trans (howner _ e f (Or.inl hl) hf)
  intro v
  obtain ⟨e,he|he⟩ := hinc v
  · exact he ▸ h (l e) e (Or.inl rfl)
  · exact he ▸ (h (l e) e (Or.inl rfl)).trans (reach_edge tail head (fun _ => True) e trivial)

#print axioms owner_support_cycle
#print axioms quotient_dual_reach
#print axioms cut_connected_of_owner_boundaries

/-- Lift a path by endpoint-preserving maps. No injectivity requirement:
the source may be an actual support subtype of the target graph. -/
theorem reach_map {V W E H : Type*}
    (tail head : E → V) (ct ch : H → W)
    (fv : V → W) (fe : E → H)
    (ht : ∀ e,fv (tail e)=ct (fe e))
    (hh : ∀ e,fv (head e)=ch (fe e))
    {a b : V} (h : DualReach tail head (fun _ => True) a b) :
    DualReach ct ch (fun _ => True) (fv a) (fv b) := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hstep ih =>
    obtain ⟨e,_,he⟩ := hstep
    apply ih.tail
    refine ⟨fe e,trivial,?_⟩
    rcases he with ⟨hl,hr⟩|⟨hl,hr⟩
    · exact Or.inl ⟨(ht e).symm.trans (congrArg fv hl),(hh e).symm.trans (congrArg fv hr)⟩
    · exact Or.inr ⟨(ht e).symm.trans (congrArg fv hl),(hh e).symm.trans (congrArg fv hr)⟩

/-- Canonical active vertex type: never count vertices not incident to
a retained edge. This is an actual subtype, not a new graph model. -/
abbrev ActiveVertex {V E : Type*} (tail head : E → V) :=
  {v : V // ∃ e,tail e=v ∨ head e=v}

def activeTail {V E : Type*} (tail head : E → V) (e : E) : ActiveVertex tail head :=
  ⟨tail e,⟨e,Or.inl rfl⟩⟩

def activeHead {V E : Type*} (tail head : E → V) (e : E) : ActiveVertex tail head :=
  ⟨head e,⟨e,Or.inr rfl⟩⟩

theorem active_incident {V E : Type*} (tail head : E → V) (v : ActiveVertex tail head) :
    ∃ e,activeTail tail head e=v ∨ activeHead tail head e=v := by
  obtain ⟨e,he|he⟩ := v.2
  · exact ⟨e,Or.inl (Subtype.ext he)⟩
  · exact ⟨e,Or.inr (Subtype.ext he)⟩

theorem boundary_one_iff {F E K : Type*} [DecidableEq K]
    (l r : E → F) (label : F → K) (i : K) (e : E) :
    boundary l r (ownerBit label i) e=1 ↔
      (label (l e)=i ∧ label (r e) ≠ i) ∨ (label (r e)=i ∧ label (l e) ≠ i) := by
  have hm : -(1:Bit)=1 := by decide
  unfold boundary ownerBit
  by_cases h1 : label (l e)=i <;> by_cases h2 : label (r e)=i <;> simp_all

/-- Derive the cut Euler equation directly from the full mesh data
and the target exterior cycle. Each bounded owner's support is
constructed as a subtype of the actual cut vertices, and its
connectivity follows from the minimal-even-mask theorem. -/
theorem cut_euler_from_full_mesh {V W E F K : Type*}
    [DecidableEq V] [DecidableEq W] [DecidableEq K]
    [Fintype V] [Fintype W] [Fintype E] [Fintype F] [Fintype K]
    (tail head : E → V) (l r : E → Option F)
    (label : Option F → Option K) (rep : Option K → Option F)
    (hlabel : label none=none) (hrep : ∀ i,label (rep i)=i) (hrep0 : rep none=none)
    (p : V) (hprimal : ∀ v,DualReach tail head (fun _ => True) p v)
    (hdual : ∀ f,DualReach l r (fun _ => True) none f)
    (heuler : Fintype.card E+1=Fintype.card V+Fintype.card F)
    (heven : ∀ x : F → Bit,EvenMask tail head (boundary l r (faceExtend x)))
    (hin : ∀ f,DualReach l r (fun e => label (l e)=label (r e)) (rep (label f)) f)
    (hout : ∀ i : K,∀ f,label f ≠ some i →
      DualReach l r (fun e => label (l e) ≠ some i ∧ label (r e) ≠ some i) none f)
    (ct ch : {e : E // label (l e) ≠ label (r e)} → W)
    (emb : W → V) (hemb : Function.Injective emb)
    (ht : ∀ e,emb (ct e)=tail e.1) (hh : ∀ e,emb (ch e)=head e.1)
    (hinc : ∀ w,∃ e,ct e=w ∨ ch e=w)
    (o : W)
    (hbase : ∀ e,label (l e.1)=none ∨ label (r e.1)=none →
      DualReach ct ch (fun _ => True) o (ct e)) :
    Fintype.card {e : E // label (l e) ≠ label (r e)}+1=Fintype.card W+Fintype.card K ∧
      ∀ w,DualReach ct ch (fun _ => True) o w := by
  classical
  let keep : E → Prop := fun e => label (l e) ≠ label (r e)
  let cl : {e // keep e} → Option K := fun e => label (l e.1)
  let cr : {e // keep e} → Option K := fun e => label (r e.1)
  have hc : ∀ z,EvenMask tail head z → ∃ x : F → Bit,boundary l r (faceExtend x)=z :=
    fun z hz => (mesh_boundary_complete tail head p l r hprimal hdual heuler heven z hz).exists
  have hq : ∀ i,DualReach cl cr (fun _ => True) none i := by
    intro i
    have h := quotient_dual_reach l r label (hdual (rep i))
    rw [hlabel,hrep] at h
    exact h
  have howner (i : Option K) (e f : {e // keep e})
      (he : cl e=i ∨ cr e=i) (hf : cl f=i ∨ cr f=i) :
      DualReach ct ch (fun _ => True) (ct e) (ct f) := by
    cases i with
    | none =>
      exact (reach_symm ct ch _ (hbase e he)).trans (hbase f hf)
    | some j =>
      let z := boundary l r (ownerBit label (some j))
      have hsel : ∀ e : E,z e=1 → keep e := by
        intro e h
        rcases (boundary_one_iff l r label (some j) e).mp h with h|h
        · exact fun heq => h.2 (heq ▸ h.1)
        · exact fun heq => h.2 (heq.symm ▸ h.1)
      let fe : {e // z e=1} → {e // keep e} := fun e => ⟨e.1,hsel e.1 e.2⟩
      let t : {e // z e=1} → W := ct ∘ fe
      let h : {e // z e=1} → W := ch ∘ fe
      let X := ActiveVertex t h
      let _ : Fintype X := Fintype.ofFinite _
      let _ : DecidableEq X := Classical.decEq _
      let et : {e // z e=1} → X := activeTail t h
      let eh : {e // z e=1} → X := activeHead t h
      let ex : X → V := fun x => emb x.1
      have hex : Function.Injective ex := fun a b hab => Subtype.ext (hemb hab)
      have hti (e : {e // z e=1}) : ex (et e)=tail e.1 := ht (fe e)
      have hhi (e : {e // z e=1}) : ex (eh e)=head e.1 := hh (fe e)
      have hown : ∀ f,label f=some j →
          DualReach l r (fun e => label (l e)=some j ∧ label (r e)=some j) (rep (some j)) f := by
        intro f hf
        have hr := hin f
        rw [hf] at hr
        have haux : ∀ b, DualReach l r (fun e => label (l e)=label (r e)) (rep (some j)) b →
            label b=some j ∧
            DualReach l r (fun e => label (l e)=some j ∧ label (r e)=some j)
              (rep (some j)) b := by
          intro b hb
          induction hb with
          | refl => exact ⟨hrep _,Relation.ReflTransGen.refl⟩
          | tail _ hs ih =>
            obtain ⟨a,ha,hd⟩ := hs
            rcases hd with ⟨hl,hr⟩|⟨hl,hr⟩
            · have h1 : label (l a)=some j := hl.symm ▸ ih.1
              have h2 : label (r a)=some j := ha ▸ h1
              exact ⟨hr ▸ h2,ih.2.tail ⟨a,⟨h1,h2⟩,Or.inl ⟨hl,hr⟩⟩⟩
            · have h2 : label (r a)=some j := hr.symm ▸ ih.1
              have h1 : label (l a)=some j := ha.symm ▸ h2
              exact ⟨hl ▸ h1,ih.2.tail ⟨a,⟨h1,h2⟩,Or.inr ⟨hl,hr⟩⟩⟩
        exact (haux _ hr).2
      have hnot : label none ≠ some j := by simp [hlabel]
      obtain ⟨⟨x,hx⟩,_⟩ := owner_support_cycle tail head l r label (some j) (rep (some j))
        hnot (hrep _) (hdual _) hown (hout j) heven hc et eh ex hex hti hhi (active_incident t h)
      have hm (a : {e // keep e}) (ha : cl a=some j ∨ cr a=some j) : z a.1=1 := by
        apply (boundary_one_iff l r label (some j) a.1).mpr
        rcases ha with ha|ha
        · exact Or.inl ⟨ha,fun hb => a.2 (ha.trans hb.symm)⟩
        · exact Or.inr ⟨ha,fun hb => a.2 (hb.trans ha.symm)⟩
      let ee : {e // z e=1} := ⟨e.1,hm e he⟩
      let ff : {e // z e=1} := ⟨f.1,hm f hf⟩
      have hp := (reach_symm et eh _ (hx (et ee))).trans (hx (et ff))
      exact reach_map et eh ct ch (fun x : X => x.1) fe (fun _ => rfl) (fun _ => rfl) hp
  have hconn := cut_connected_of_owner_boundaries ct ch cl cr none o hq hinc hbase howner
  exact ⟨cut_owner_euler tail head l r label rep hlabel hrep hrep0 hdual hin heven hc
    ct ch emb hemb ht hh o hconn,hconn⟩

#print axioms reach_map
#print axioms active_incident
#print axioms boundary_one_iff
#print axioms cut_euler_from_full_mesh

end DudeneyReflections.E.Round9
