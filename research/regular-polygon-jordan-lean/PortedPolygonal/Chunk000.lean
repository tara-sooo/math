-- MODIFIED source layout / imports for Lean 4.32.2 by the RegularJordan port.
-- Based on Kaito Ariga, kanicoro0/regular-polygon-dissection, 757b4a18eea87584707afe09edc34cd3d36325cd.
-- Apache-2.0. See the vendor license and attribution.
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.CharP.Two
import Mathlib.Algebra.Field.Subfield.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Ring.Parity
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.List.FinRange
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.GroupTheory.Perm.Cycle.Basic
import Mathlib.GroupTheory.Perm.Finite
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.Matrix.BilinearForm
import Mathlib.Logic.Equiv.Defs
import Mathlib.Logic.Equiv.Prod
import Mathlib.Logic.Equiv.Sum
import Mathlib.Logic.Function.Basic
import Mathlib.Logic.Relation
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.SetTheory.Cardinal.Order
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring
import Mathlib.Tactic.SplitIfs
import Mathlib.Topology.Connected.Basic
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Topology.LocallyFinite
import Mathlib.Topology.MetricSpace.Basic
import PolygonDissection.ProblemStatement

section
-- Source: PolygonDissection/CornerSlots.lean
-- import hoisted: import Mathlib.Logic.Equiv.Defs

/-! Standalone lemmas: corner-indexed true edges and endpoint slots.
The geometry supplies the true-corner successor and the correspondence
of corners, including the orientation-reversing successor law. -/

namespace PolygonDissection.CornerSlots

variable {A : Type*}

def edgeOf (s : A ≃ A) (d : A × Bool) : A :=
  if d.2 then s.symm d.1 else d.1

def slot (s : A ≃ A) (a : A) (b : Bool) : A × Bool :=
  if b then (s a,true) else (a,false)

/-- Both edge ends and both corner sides use the same product type.
This is the only conversion between the two Boolean conventions. -/
def edgeSlots (s : A ≃ A) : (A × Bool) ≃ (A × Bool) where
  toFun d := slot s d.1 d.2
  invFun d := (edgeOf s d,d.2)
  left_inv := by
    rintro ⟨a,b⟩
    cases b <;> simp [slot,edgeOf]
  right_inv := by
    rintro ⟨a,b⟩
    cases b <;> simp [slot,edgeOf]

def cornerFlip (d : A × Bool) : A × Bool := (d.1,!d.2)

def edgeFlip (s : A ≃ A) (d : A × Bool) : A × Bool :=
  if d.2 then (s.symm d.1,false) else (s d.1,true)

theorem edgeFlip_involutive (s : A ≃ A) :
    Function.Involutive (edgeFlip s) := by
  rintro ⟨a,b⟩
  cases b <;> simp [edgeFlip]

theorem edgeOf_flip (s : A ≃ A) (d : A × Bool) :
    edgeOf s (edgeFlip s d) = edgeOf s d := by
  rcases d with ⟨a,b⟩
  cases b <;> simp [edgeOf,edgeFlip]

/-- The whole corner correspondence induces the endpoint correspondence
without choosing a separate map of edges or their endpoints. -/
def congrSlot (c : A → A) (rev : A → Bool) (d : A × Bool) : A × Bool :=
  (c d.1, Bool.xor d.2 (rev d.1))

theorem congrSlot_involutive (c : A → A) (rev : A → Bool)
    (hc : Function.Involutive c) (hr : ∀ a, rev (c a) = rev a) :
    Function.Involutive (congrSlot c rev) := by
  rintro ⟨a,b⟩
  cases b <;> cases h : rev a <;>
    simp [congrSlot,h,hc a,hr]

def congrEdge (s : A ≃ A) (c : A → A) (rev : A → Bool) (a : A) : A :=
  if rev a then s.symm (c a) else c a

/-- The edge map is read off from the corner map. The successor law is
geometric (congruence preserves true edges and their orientation). -/
theorem edgeOf_congrSlot (s : A ≃ A) (c : A → A) (rev : A → Bool)
    (hr : ∀ a, rev (s a) = rev a)
    (hs : ∀ a, c (s a) = if rev a then s.symm (c a) else s (c a))
    (d : A × Bool) :
    edgeOf s (congrSlot c rev d) = congrEdge s c rev (edgeOf s d) := by
  rcases d with ⟨a,b⟩
  cases b
  · cases h : rev a <;> simp [edgeOf,congrSlot,congrEdge,h]
  · have hrev : rev (s.symm a) = rev a := by
      simpa using (hr (s.symm a)).symm
    have hsucc := hs (s.symm a)
    rw [s.apply_symm_apply,hrev] at hsucc
    cases h : rev a
    · simp [edgeOf,congrSlot,congrEdge,h,hrev] at ⊢
      simp [h] at hsucc
      rw [hsucc, s.symm_apply_apply]
    · simp [edgeOf,congrSlot,congrEdge,h,hrev] at ⊢
      simpa [h] using hsucc

end PolygonDissection.CornerSlots
end

section
-- Source: PolygonDissection/DirectedAngle.lean
-- import hoisted: import Mathlib.Analysis.SpecialFunctions.Complex.Arg
-- import hoisted: import Mathlib.Tactic.Linarith
-- import hoisted: import Mathlib.Tactic.Ring
-- import hoisted: import Mathlib.Tactic.Positivity
-- import hoisted: import Mathlib.Tactic.NormNum
-- import hoisted: import Mathlib.Tactic.Abel

/-! A real positive angular gap with the same formula as
LocalCyclicOrder.gap at period 2*pi. Use Mathlib's quotient angle
only for transport; keep real representatives for finite angle sums.
Draft pending build. -/
namespace PolygonDissection.DirectedAngle
open scoped ComplexConjugate Real
noncomputable section

def turn (u v : ℂ) : ℝ :=
  Complex.arg v - Complex.arg u +
    if Complex.arg v < Complex.arg u then 2*Real.pi else 0

theorem turn_range (u v : ℂ) : 0≤turn u v ∧ turn u v<2*Real.pi := by
  have hu := Complex.arg_mem_Ioc u
  have hv := Complex.arg_mem_Ioc v
  unfold turn
  split_ifs <;> constructor <;> linarith [hu.1,hu.2,hv.1,hv.2,Real.pi_pos]

theorem turn_zero_iff (u v : ℂ) : turn u v=0 ↔ Complex.arg u=Complex.arg v := by
  have hu := Complex.arg_mem_Ioc u
  have hv := Complex.arg_mem_Ioc v
  unfold turn
  split_ifs <;> constructor <;> intro h <;>
    linarith [hu.1,hu.2,hv.1,hv.2,Real.pi_pos]

theorem turn_coe (u v : ℂ) :
    (turn u v : Real.Angle) = (Complex.arg v : Real.Angle)-(Complex.arg u : Real.Angle) := by
  unfold turn
  split_ifs <;> simp only [Real.Angle.coe_add,Real.Angle.coe_sub,
    Real.Angle.coe_two_pi,Real.Angle.coe_zero,add_zero]

/-- The quotient angle identifies no distinct real representatives
in the half-open interval [0,2*pi). -/
theorem eq_of_phase {x y : ℝ}
    (hx : 0≤x ∧ x<2*Real.pi) (hy : 0≤y ∧ y<2*Real.pi)
    (h : (x : Real.Angle)=(y : Real.Angle)) : x=y := by
  obtain ⟨k,hk⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.mp h
  rcases lt_trichotomy k 0 with hn|hz|hp
  · have hk1 : k≤-1 := by omega
    have hkr : (k:ℝ)≤-1 := by exact_mod_cast hk1
    have hh := mul_le_mul_of_nonneg_left hkr (show 0≤2*Real.pi by positivity)
    linarith [hx.1,hy.2]
  · subst k
    norm_num at hk
    linarith
  · have hk1 : 1≤k := by omega
    have hkr : (1:ℝ)≤(k:ℝ) := by exact_mod_cast hk1
    have hh := mul_le_mul_of_nonneg_left hkr (show 0≤2*Real.pi by positivity)
    linarith [hx.2,hy.1]

theorem turn_pos_of_different_rays {u v : ℂ}
    (h : Complex.arg u≠Complex.arg v) : 0<turn u v :=
  lt_of_le_of_ne (turn_range u v).1
    (fun he => h ((turn_zero_iff u v).mp he.symm))

/-- Multiplication by a common nonzero complex number preserves the
angular gap. No independent sine/cosine transport proof is needed. -/
theorem turn_mul (q u v : ℂ) (hq : q≠0) (hu : u≠0) (hv : v≠0) :
    turn (q*u) (q*v)=turn u v := by
  apply eq_of_phase (turn_range _ _) (turn_range _ _)
  rw [turn_coe,turn_coe,Complex.arg_mul_coe_angle hq hu,
    Complex.arg_mul_coe_angle hq hv]
  abel

/-- Reflection reverses the order of the two rays, preserving the
piece's interior angle (including reflex angles). -/
theorem turn_conj (u v : ℂ) : turn (conj v) (conj u)=turn u v := by
  apply eq_of_phase (turn_range _ _) (turn_range _ _)
  rw [turn_coe,turn_coe,Complex.arg_conj_coe_angle,Complex.arg_conj_coe_angle]
  abel

theorem turn_opposite (u : ℂ) (hu : u≠0) : turn u (-u)=Real.pi := by
  apply eq_of_phase (turn_range _ _) ⟨Real.pi_pos.le,by linarith [Real.pi_pos]⟩
  rw [turn_coe,Complex.arg_neg_coe_angle hu]
  abel

theorem turn_positive_scale (u v : ℂ) (a b : ℝ) (ha : 0<a) (hb : 0<b) :
    turn ((a:ℂ)*u) ((b:ℂ)*v)=turn u v := by
  unfold turn
  rw [Complex.arg_real_mul u ha,Complex.arg_real_mul v hb]

theorem turn_sin (u v : ℂ) :
    Real.sin (turn u v)=Real.sin (Complex.arg v-Complex.arg u) := by
  unfold turn
  split_ifs
  · rw [Real.sin_add,Real.sin_two_pi,Real.cos_two_pi]
    ring
  · rw [add_zero]

theorem turn_cos (u v : ℂ) :
    Real.cos (turn u v)=Real.cos (Complex.arg v-Complex.arg u) := by
  unfold turn
  split_ifs
  · rw [Real.cos_add,Real.sin_two_pi,Real.cos_two_pi]
    ring
  · rw [add_zero]

theorem turn_det (u v : ℂ) :
    ‖u‖*‖v‖*Real.sin (turn u v)=u.re*v.im-u.im*v.re := by
  rw [turn_sin,Real.sin_sub]
  calc
    _ = (‖u‖*Real.cos (Complex.arg u))*(‖v‖*Real.sin (Complex.arg v)) -
        (‖u‖*Real.sin (Complex.arg u))*(‖v‖*Real.cos (Complex.arg v)) := by ring
    _ = _ := by simp only [Complex.norm_mul_cos_arg,Complex.norm_mul_sin_arg]

theorem turn_dot (u v : ℂ) :
    ‖u‖*‖v‖*Real.cos (turn u v)=u.re*v.re+u.im*v.im := by
  rw [turn_cos,Real.cos_sub]
  calc
    _ = (‖u‖*Real.cos (Complex.arg u))*(‖v‖*Real.cos (Complex.arg v)) +
        (‖u‖*Real.sin (Complex.arg u))*(‖v‖*Real.sin (Complex.arg v)) := by ring
    _ = _ := by simp only [Complex.norm_mul_cos_arg,Complex.norm_mul_sin_arg]

end
end PolygonDissection.DirectedAngle
end

section
-- Source: PolygonDissection/FiniteClosedCover.lean
-- import hoisted: import Mathlib.Topology.Connected.Basic

/-!
Finite closed covers with labels constant on overlaps.
Standalone lemmas, Mathlib v4.19.0.
The two-set connectedness lemma and finite closed union API were
checked against the tagged Mathlib source. No root import is added.
-/

open Set
namespace PolygonDissection.FiniteClosedCover

/-- No relative topology, disjoint family, or connectedness of the
covering sets is required. Compatibility need only hold on J. -/
theorem label_constant {X I L : Type*} [TopologicalSpace X] [Finite I]
    (J : Set X) (E : I → Set X) (c : I → L)
    (hJ : IsPreconnected J) (hc : ∀ i, IsClosed (E i))
    (hcover : J ⊆ ⋃ i, E i)
    (hcompat : ∀ i j x, x ∈ J → x ∈ E i → x ∈ E j → c i = c j)
    {i j : I} (hi : (J ∩ E i).Nonempty) (hj : (J ∩ E j).Nonempty) :
    c i = c j := by
  classical
  by_contra hne
  let A : Set X := ⋃ k, if c k = c i then E k else ∅
  let B : Set X := ⋃ k, if c k = c i then ∅ else E k
  have hA : IsClosed A := by
    apply isClosed_iUnion_of_finite
    intro k
    by_cases hk : c k = c i <;> simp [hk, hc k]
  have hB : IsClosed B := by
    apply isClosed_iUnion_of_finite
    intro k
    by_cases hk : c k = c i <;> simp [hk, hc k]
  have hAB : J ⊆ A ∪ B := by
    intro x hx
    obtain ⟨k,hk⟩ := mem_iUnion.mp (hcover hx)
    by_cases he : c k = c i
    · exact Or.inl (mem_iUnion.mpr ⟨k,by simpa [he] using hk⟩)
    · exact Or.inr (mem_iUnion.mpr ⟨k,by simpa [he] using hk⟩)
  obtain ⟨x,hxJ,hxi⟩ := hi
  obtain ⟨y,hyJ,hyj⟩ := hj
  have hxA : x ∈ A := mem_iUnion.mpr ⟨i,by simpa using hxi⟩
  have hne' : c j ≠ c i := fun h => hne h.symm
  have hyB : y ∈ B := mem_iUnion.mpr ⟨j,by simpa [hne'] using hyj⟩
  obtain ⟨z,hzJ,hzA,hzB⟩ :=
    isPreconnected_closed_iff.mp hJ A B hA hB hAB
      ⟨x,hxJ,hxA⟩ ⟨y,hyJ,hyB⟩
  obtain ⟨k,hzk⟩ := mem_iUnion.mp hzA
  obtain ⟨l,hzl⟩ := mem_iUnion.mp hzB
  by_cases hk : c k = c i
  · by_cases hl : c l = c i
    · simp [hl] at hzl
    · have hke : z ∈ E k := by simpa [hk] using hzk
      have hle : z ∈ E l := by simpa [hl] using hzl
      exact hl ((hcompat k l z hzJ hke hle).symm.trans hk)
  · simp [hk] at hzk

/-- The special case used to identify the unique other raw edge and
the unique true edge containing an open segment. -/
theorem unique_cover {X I : Type*} [TopologicalSpace X] [Finite I]
    (J : Set X) (E : I → Set X) (hJ : IsPreconnected J)
    (hne : J.Nonempty) (hc : ∀ i, IsClosed (E i))
    (hcover : J ⊆ ⋃ i, E i)
    (hcompat : ∀ i j x, x ∈ J → x ∈ E i → x ∈ E j → i = j) :
    ∃! i, J ⊆ E i := by
  obtain ⟨x,hx⟩ := hne
  obtain ⟨i,hi⟩ := mem_iUnion.mp (hcover hx)
  refine ⟨i, ?_, ?_⟩
  · intro y hy
    obtain ⟨j,hj⟩ := mem_iUnion.mp (hcover hy)
    have he : i = j :=
      label_constant J E id hJ hc hcover hcompat ⟨x,hx,hi⟩ ⟨y,hy,hj⟩
    exact he.symm ▸ hj
  · intro j hj
    exact hcompat j i x hx (hj hx) hi


/-- Apply the closed cover directly to cell occurrences, not to raw edges.
The open part of a cell is its complement of the common vertex set.
The pointwise second occurrence is supplied by the geometric owner and
subdivision lemmas. No affine change of parameter between two edges is
needed to deduce equality of the closed cells. -/
theorem unique_cell_partner {X D : Type*} [TopologicalSpace X] [Finite D]
    (V : Set X) (C : D → Set X)
    (hc : ∀ d, IsClosed (C d))
    (hconn : ∀ d, IsPreconnected (C d \ V))
    (hne : ∀ d, (C d \ V).Nonempty)
    (hclosure : ∀ d, closure (C d \ V) = C d)
    (htwo : ∀ d x, x ∈ C d \ V →
      ∃! e, e ≠ d ∧ x ∈ C e) (d : D) :
    ∃! e, e ≠ d ∧ C e = C d := by
  classical
  have hsub (a : D) : ∃ e : {e : D // e ≠ a}, C a \ V ⊆ C e.val := by
    have hcover : C a \ V ⊆ ⋃ e : {e : D // e ≠ a}, C e.val := by
      intro x hx
      obtain ⟨e, he, _⟩ := htwo a x hx
      exact mem_iUnion.mpr ⟨⟨e, he.1⟩, he.2⟩
    have hcompat (i j : {e : D // e ≠ a}) (x : X)
        (hx : x ∈ C a \ V) (hi : x ∈ C i.val) (hj : x ∈ C j.val) :
        i = j := by
      obtain ⟨e, _, hu⟩ := htwo a x hx
      exact Subtype.ext ((hu i.val ⟨i.property, hi⟩).trans
        (hu j.val ⟨j.property, hj⟩).symm)
    obtain ⟨e, he, _⟩ := unique_cover (C a \ V)
      (fun e : {e : D // e ≠ a} => C e.val) (hconn a) (hne a)
      (fun e => hc e.val) hcover hcompat
    exact ⟨e, he⟩
  obtain ⟨e, he⟩ := hsub d
  have hforward : C d ⊆ C e.val := by
    have h := closure_minimal he (hc e.val)
    rwa [hclosure d] at h
  obtain ⟨x, hx⟩ := hne d
  have hxe : x ∈ C e.val \ V := ⟨he hx, hx.2⟩
  obtain ⟨f, hf⟩ := hsub e.val
  obtain ⟨g, _, hg⟩ := htwo e.val x hxe
  have hfd : f.val = d :=
    (hg f.val ⟨f.property, hf hxe⟩).trans
      (hg d ⟨fun h => e.property h.symm, hx.1⟩).symm
  have hback : C e.val ⊆ C d := by
    have h := closure_minimal hf (hc f.val)
    rwa [hclosure e.val, hfd] at h
  refine ⟨e.val, ⟨e.property, le_antisymm hback hforward⟩, ?_⟩
  intro b hb
  obtain ⟨k, _, hk⟩ := htwo d x hx
  have hxb : x ∈ C b := hb.2.symm ▸ hx.1
  exact (hk b ⟨hb.1, hxb⟩).trans (hk e.val ⟨e.property, he hx⟩).symm

/-- The two occurrences of a closed cell are paired by an involution.
This is the unoriented twin; the geometric orientation law is separate. -/
theorem cell_partner_involution {X D : Type*} [TopologicalSpace X] [Finite D]
    (V : Set X) (C : D → Set X)
    (hc : ∀ d, IsClosed (C d))
    (hconn : ∀ d, IsPreconnected (C d \ V))
    (hne : ∀ d, (C d \ V).Nonempty)
    (hclosure : ∀ d, closure (C d \ V) = C d)
    (htwo : ∀ d x, x ∈ C d \ V →
      ∃! e, e ≠ d ∧ x ∈ C e) :
    ∃ t : D → D, Function.Involutive t ∧
      ∀ d, t d ≠ d ∧ C (t d) = C d := by
  classical
  let H := fun d => unique_cell_partner V C hc hconn hne hclosure htwo d
  let t : D → D := fun d => Classical.choose (H d)
  have ht (d : D) : (t d ≠ d ∧ C (t d) = C d) ∧
      ∀ b, (b ≠ d ∧ C b = C d) → b = t d :=
    Classical.choose_spec (H d)
  refine ⟨t, ?_, fun d => (ht d).1⟩
  intro d
  exact ((ht (t d)).2 d
    ⟨fun h => (ht d).1.1 h.symm, (ht d).1.2.symm⟩).symm


/-- A unique intermediate occurrence and a unique finer occurrence over it
give a unique finer occurrence directly. Use first for raw edges within a
region, then for consecutive parameter cells within that raw edge. -/
theorem unique_occurrence_of_unique_intermediate {D E : Type*}
    (raw : D → E) (P : D → Prop) (R : E → Prop)
    (hmem : ∀ d, P d → R (raw d))
    (hraw : ∃! e, R e)
    (hfiber : ∀ e, R e → ∃! d, raw d = e ∧ P d) :
    ∃! d, P d := by
  obtain ⟨e, he, huniq⟩ := hraw
  obtain ⟨d, hd, hduniq⟩ := hfiber e he
  refine ⟨d, hd.2, ?_⟩
  intro b hb
  exact hduniq b ⟨huniq (raw b) (hmem b hb), hb⟩

/-- Two owning labels, each represented by a unique occurrence at the
point, imply precisely one other occurrence. The owner need not be
decidable and the occurrence type need not be finite. -/
theorem unique_other_of_two_owners {D L : Type*}
    (owner : D → L) (P : D → Prop) (Q : L → Prop)
    (hmem : ∀ d, P d → Q (owner d))
    (hfiber : ∀ i, Q i → ∃! d, owner d = i ∧ P d)
    (htwo : ∃ i j, i ≠ j ∧ ∀ k, Q k ↔ k = i ∨ k = j)
    (d : D) (hd : P d) :
    ∃! e, e ≠ d ∧ P e := by
  obtain ⟨i, j, hij, hQ⟩ := htwo
  have hsame (b : D) (h : owner b = owner d) (hb : P b) : b = d := by
    obtain ⟨c, _, hc⟩ := hfiber (owner d) (hmem d hd)
    exact (hc b ⟨h, hb⟩).trans (hc d ⟨rfl, hd⟩).symm
  have hother : ∃! k, k ≠ owner d ∧ Q k := by
    rcases (hQ (owner d)).mp (hmem d hd) with hi | hj
    · rw [hi]
      refine ⟨j, ⟨fun h => hij h.symm, (hQ j).mpr (Or.inr rfl)⟩, ?_⟩
      intro k hk
      exact ((hQ k).mp hk.2).resolve_left hk.1
    · rw [hj]
      refine ⟨i, ⟨hij, (hQ i).mpr (Or.inl rfl)⟩, ?_⟩
      intro k hk
      exact ((hQ k).mp hk.2).resolve_right hk.1
  obtain ⟨k, hk, hkuniq⟩ := hother
  obtain ⟨e, he, heuniq⟩ := hfiber k hk.2
  refine ⟨e, ⟨?_, he.2⟩, ?_⟩
  · intro h
    exact hk.1 (he.1.symm.trans (congrArg owner h))
  · intro b hb
    have hn : owner b ≠ owner d := fun h => hb.1 (hsame b h hb.2)
    exact heuniq b ⟨hkuniq (owner b) ⟨hn, hmem b hb.2⟩, hb.2⟩

/-- The actual owner-to-twin interface. Off the common vertex set, each
boundary label has exactly one occurrence, and each occurring boundary
point has exactly two labels. The remaining hypotheses describe individual
nondegenerate cells; no matching, orientation or global incidence is assumed. -/
theorem cell_partner_of_two_owners {X D L : Type*}
    [TopologicalSpace X] [Finite D]
    (V : Set X) (C : D → Set X) (B : L → Set X) (owner : D → L)
    (hc : ∀ d, IsClosed (C d))
    (hconn : ∀ d, IsPreconnected (C d \ V))
    (hne : ∀ d, (C d \ V).Nonempty)
    (hclosure : ∀ d, closure (C d \ V) = C d)
    (hmem : ∀ d x, x ∈ C d → x ∈ B (owner d))
    (hfiber : ∀ i x, x ∉ V → x ∈ B i →
      ∃! d, owner d = i ∧ x ∈ C d)
    (howners : ∀ i x, x ∉ V → x ∈ B i →
      ∃ j k, j ≠ k ∧ ∀ l, x ∈ B l ↔ l = j ∨ l = k) :
    ∃ t : D → D, Function.Involutive t ∧
      ∀ d, t d ≠ d ∧ C (t d) = C d ∧ owner (t d) ≠ owner d := by
  have htwo (d : D) (x : X) (hx : x ∈ C d \ V) :
      ∃! e, e ≠ d ∧ x ∈ C e :=
    unique_other_of_two_owners owner (fun e => x ∈ C e) (fun i => x ∈ B i)
      (fun e he => hmem e x he)
      (fun i hi => hfiber i x hx.2 hi)
      (howners (owner d) x hx.2 (hmem d x hx.1)) d hx.1
  obtain ⟨t, ht, hpair⟩ := cell_partner_involution V C hc hconn hne hclosure htwo
  refine ⟨t, ht, fun d => ⟨(hpair d).1, (hpair d).2, ?_⟩⟩
  intro heq
  obtain ⟨x, hx⟩ := hne d
  obtain ⟨b, _, hb⟩ := hfiber (owner d) x hx.2 (hmem d x hx.1)
  have hxt : x ∈ C (t d) := (hpair d).2.symm ▸ hx.1
  have htd : t d = d := (hb (t d) ⟨heq, hxt⟩).trans (hb d ⟨rfl, hx.1⟩).symm
  exact (hpair d).1 htd

end PolygonDissection.FiniteClosedCover
end

section
-- Source: PolygonDissection/FiniteCycleOrder.lean
-- Modified for Lean 4.32.2 by the RegularJordan port; upstream 757b4a18, Apache-2.0.
-- import hoisted: import Mathlib.GroupTheory.Perm.Cycle.Basic
-- import hoisted: import Mathlib.Data.List.FinRange

/-! Number a finite single orbit with a prescribed origin.
Used both for face cycles and for vertex rotations; no search over words.
Draft pending target build and audit. -/
namespace PolygonDissection.FiniteCycleOrder
open Set
noncomputable section

variable {X : Type*} [Finite X] (f : Equiv.Perm X) (S : Finset X)

theorem cycle_of_iterates
    (hmem : ∀ x, x ∈ S ↔ f x ∈ S)
    (hreach : ∀ x ∈ S, ∀ y ∈ S, ∃ m : ℕ, (f : X → X)^[m] x = y) :
    f.IsCycleOn (S : Set X) := by
  refine ⟨⟨?_,f.injective.injOn,?_⟩,?_⟩
  · intro x hx
    exact (hmem x).mp hx
  · intro y hy
    refine ⟨f.symm y,?_,f.apply_symm_apply y⟩
    apply (hmem (f.symm y)).mpr
    simpa only [Equiv.apply_symm_apply] using (show y ∈ S from hy)
  · intro x hx y hy
    obtain ⟨m,hm⟩ := hreach x hx y hy
    refine ⟨(m : ℤ),?_⟩
    rw [zpow_natCast]
    simpa only [Equiv.Perm.iterate_eq_pow] using hm

variable (h : f.IsCycleOn (S : Set X)) (a : X) (ha : a ∈ S)

def orbitMap (i : Fin S.card) : ↥S :=
  ⟨(f ^ i.val) a,h.1.mapsTo.perm_pow _ ha⟩

theorem orbitMap_bijective : Function.Bijective (orbitMap f S h a ha) := by
  constructor
  · intro i j hij
    apply Fin.ext
    have he : (f ^ i.val) a = (f ^ j.val) a := congrArg Subtype.val hij
    have hm := (h.pow_apply_eq_pow_apply ha).mp he
    exact hm.eq_of_lt_of_lt i.isLt j.isLt
  · intro x
    obtain ⟨i,hi,he⟩ := h.exists_pow_eq ha x.property
    exact ⟨⟨i,hi⟩,Subtype.ext he⟩

def numbering : Fin S.card ≃ ↥S :=
  Equiv.ofBijective _ (orbitMap_bijective f S h a ha)

theorem numbering_zero :
    (numbering f S h a ha ⟨0,Finset.card_pos.mpr ⟨a,ha⟩⟩).val = a := by
  change (f ^ (0 : ℕ)) a = a
  simp

theorem numbering_step (i : Fin S.card) :
    f (numbering f S h a ha i).val =
      (numbering f S h a ha
        ⟨(i.val+1)%S.card,Nat.mod_lt _ (Finset.card_pos.mpr ⟨a,ha⟩)⟩).val := by
  change f ((f ^ i.val) a) = (f ^ ((i.val+1)%S.card)) a
  have hm : (i.val+1) % S.card ≡ i.val+1 [MOD S.card] := by
    unfold Nat.ModEq
    rw [Nat.mod_mod]
  have he := (h.pow_apply_eq_pow_apply ha).mpr hm
  rw [he,pow_succ',Equiv.Perm.mul_apply]

/-- Use the very same numbering as a nonempty duplicate-free list. -/
def orbitList : List X :=
  (List.finRange S.card).map (fun i => (numbering f S h a ha i).val)

theorem orbitList_length : (orbitList f S h a ha).length = S.card := by
  simp [orbitList]

theorem orbitList_nodup : (orbitList f S h a ha).Nodup := by
  unfold orbitList
  apply List.Nodup.map
  · intro i j hij
    exact (numbering f S h a ha).injective (Subtype.ext hij)
  · exact List.nodup_finRange _

theorem orbitList_mem (x : X) : x ∈ orbitList f S h a ha ↔ x ∈ S := by
  constructor
  · intro hx
    obtain ⟨i,_,hi⟩ := List.mem_map.mp hx
    exact hi ▸ (numbering f S h a ha i).property
  · intro hx
    obtain ⟨i,hi⟩ := (numbering f S h a ha).surjective ⟨x,hx⟩
    exact List.mem_map.mpr ⟨i,by simp,congrArg Subtype.val hi⟩

end
end PolygonDissection.FiniteCycleOrder
end

section
-- Source: PolygonDissection/GeometricSubdivision.lean
-- Modified for Lean 4.32.2 by the RegularJordan port; upstream 757b4a18, Apache-2.0.
-- import hoisted: import Mathlib.Data.Real.Basic
-- import hoisted: import Mathlib.Data.Finset.Max
-- import hoisted: import Mathlib.Tactic.FieldSimp

namespace PolygonDissection.GeometricSubdivision

/-- Every parameter below the final endpoint lies in a consecutive closed cell.
The finite set may have arbitrary cardinality and arbitrary real elements. -/
theorem exists_consecutive_cell (s : Finset ℝ) (h0 : 0 ∈ s) (h1 : 1 ∈ s)
    (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t < 1) :
    ∃ u ∈ s, ∃ v ∈ s, u ≤ t ∧ t < v ∧ u < v ∧
      ∀ w ∈ s, ¬ (u < w ∧ w < v) := by
  classical
  let lower := s.filter (fun x => x ≤ t)
  have hl : lower.Nonempty := ⟨0, Finset.mem_filter.mpr ⟨h0, ht0⟩⟩
  let u := lower.max' hl
  have hu := Finset.mem_filter.mp (Finset.max'_mem lower hl)
  let upper := s.filter (fun x => u < x)
  have hu1 : u < 1 := lt_of_le_of_lt hu.2 ht1
  have hr : upper.Nonempty := ⟨1, Finset.mem_filter.mpr ⟨h1, hu1⟩⟩
  let v := upper.min' hr
  have hv := Finset.mem_filter.mp (Finset.min'_mem upper hr)
  have htv : t < v := by
    by_contra h
    have hvlow : v ∈ lower := Finset.mem_filter.mpr ⟨hv.1, le_of_not_gt h⟩
    have := Finset.le_max' lower v hvlow
    exact (not_lt_of_ge this) hv.2
  refine ⟨u, hu.1, v, hv.1, hu.2, htv, hv.2, ?_⟩
  intro w hw between
  have hwup : w ∈ upper := Finset.mem_filter.mpr ⟨hw, between.1⟩
  exact (not_lt_of_ge (Finset.min'_le upper w hwup)) between.2

/-- Two distinct consecutive cells have disjoint open interiors. -/
theorem consecutive_interiors_disjoint (s : Finset ℝ)
    {u v x y : ℝ} (hu : u ∈ s) (hv : v ∈ s) (hx : x ∈ s) (hy : y ∈ s)
    (huv : u < v) (hxy : x < y)
    (hc : ∀ w ∈ s, ¬ (u < w ∧ w < v))
    (hd : ∀ w ∈ s, ¬ (x < w ∧ w < y))
    (hne : (u, v) ≠ (x, y)) :
    ¬ ∃ t : ℝ, u < t ∧ t < v ∧ x < t ∧ t < y := by
  rintro ⟨t, hut, htv, hxt, hty⟩
  have hux : u = x := by
    rcases lt_trichotomy u x with h | h | h
    · exact False.elim (hc x hx ⟨h, lt_trans hxt htv⟩)
    · exact h
    · exact False.elim (hd u hu ⟨h, lt_trans hut hty⟩)
  subst x
  have hvy : v = y := by
    rcases lt_trichotomy v y with h | h | h
    · exact False.elim (hd v hv ⟨huv, h⟩)
    · exact h
    · exact False.elim (hc y hy ⟨hxy, h⟩)
  exact hne (by simp [hvy])

/-- A nonzero coordinate gives a unique parameter on every nondegenerate edge. -/
theorem affine_parameter (a b t : ℝ) (hab : a ≠ b) :
    ((a + t * (b-a)) - a) / (b-a) = t := by
  have h : b-a ≠ 0 := sub_ne_zero.mpr (Ne.symm hab)
  rw [add_sub_cancel_left, mul_div_cancel_right₀ _ h]

/-- Pull a finite collection of geometric vertices back to one edge.
The left inverse is constructed by `affine_parameter` on a nonzero coordinate. -/
theorem finite_edge_parameters {E : Type*} [DecidableEq E]
    (vertices : Finset E) (edge : ℝ → E) (parameter : E → ℝ)
    (leftInverse : Function.LeftInverse parameter edge) :
    ∃ s : Finset ℝ, 0 ∈ s ∧ 1 ∈ s ∧
      ∀ t : ℝ, edge t ∈ vertices → t ∈ s := by
  classical
  refine ⟨insert 0 (insert 1 ((vertices.filter (fun p => edge (parameter p) = p)).image parameter)), by simp, by simp, ?_⟩
  intro t ht
  apply Finset.mem_insert_of_mem
  apply Finset.mem_insert_of_mem
  exact Finset.mem_image.mpr ⟨edge t,
    Finset.mem_filter.mpr ⟨ht, congrArg edge (leftInverse t)⟩, leftInverse t⟩

/-- Finite geometric vertices supply consecutive cells on an edge, without
assuming a precomputed sorted list or a uniform bound on its length. -/
theorem edge_subdivision_exists {E : Type*} [DecidableEq E]
    (vertices : Finset E) (edge : ℝ → E) (parameter : E → ℝ)
    (leftInverse : Function.LeftInverse parameter edge) :
    ∃ s : Finset ℝ, (∀ t, edge t ∈ vertices → t ∈ s) ∧
      ∀ t : ℝ, 0 ≤ t → t < 1 →
        ∃ u ∈ s, ∃ v ∈ s, u ≤ t ∧ t < v ∧ u < v ∧
          ∀ w ∈ s, ¬ (u < w ∧ w < v) := by
  obtain ⟨s, h0, h1, hs⟩ := finite_edge_parameters vertices edge parameter leftInverse
  exact ⟨s, hs, fun t ht0 ht1 => exists_consecutive_cell s h0 h1 t ht0 ht1⟩

def edgePoint (a b : ℝ × ℝ) (t : ℝ) : ℝ × ℝ :=
  (a.1 + t * (b.1-a.1), a.2 + t * (b.2-a.2))

/-- A subdivision exists directly from arbitrary finite plane vertices and two
 distinct endpoints. No incidence certificate is assumed. -/
theorem plane_edge_subdivision_exists (vertices : Finset (ℝ × ℝ))
    (a b : ℝ × ℝ) (hab : a ≠ b) :
    ∃ s : Finset ℝ, (∀ t, edgePoint a b t ∈ vertices → t ∈ s) ∧
      ∀ t : ℝ, 0 ≤ t → t < 1 →
        ∃ u ∈ s, ∃ v ∈ s, u ≤ t ∧ t < v ∧ u < v ∧
          ∀ w ∈ s, ¬ (u < w ∧ w < v) := by
  classical
  by_cases h : a.1 = b.1
  · have h2 : a.2 ≠ b.2 := by
      intro h2
      exact hab (Prod.ext h h2)
    exact edge_subdivision_exists vertices (edgePoint a b)
      (fun p => (p.2-a.2)/(b.2-a.2))
      (fun t => affine_parameter a.2 b.2 t h2)
  · exact edge_subdivision_exists vertices (edgePoint a b)
      (fun p => (p.1-a.1)/(b.1-a.1))
      (fun t => affine_parameter a.1 b.1 t h)

/-- The cell supplied above stays inside the original segment. -/
theorem consecutive_cell_bounds (s : Finset ℝ) (h0 : 0 ∈ s) (h1 : 1 ∈ s)
    {u v t : ℝ} (hut : u ≤ t) (htv : t < v) (ht0 : 0 ≤ t) (ht1 : t < 1)
    (hc : ∀ w ∈ s, ¬ (u < w ∧ w < v)) : 0 ≤ u ∧ v ≤ 1 := by
  constructor
  · by_contra h
    exact hc 0 h0 ⟨lt_of_not_ge h, lt_of_le_of_lt ht0 htv⟩
  · by_contra h
    exact hc 1 h1 ⟨lt_of_le_of_lt hut ht1, lt_of_not_ge h⟩

end PolygonDissection.GeometricSubdivision

#print axioms PolygonDissection.GeometricSubdivision.exists_consecutive_cell
#print axioms PolygonDissection.GeometricSubdivision.consecutive_interiors_disjoint

#print axioms PolygonDissection.GeometricSubdivision.affine_parameter
#print axioms PolygonDissection.GeometricSubdivision.finite_edge_parameters
#print axioms PolygonDissection.GeometricSubdivision.edge_subdivision_exists

#print axioms PolygonDissection.GeometricSubdivision.plane_edge_subdivision_exists

#print axioms PolygonDissection.GeometricSubdivision.consecutive_cell_bounds
end

section
-- Source: PolygonDissection/LeafPairTransport.lean
-- Modified for Lean 4.32.2 by the RegularJordan port; upstream 757b4a18, Apache-2.0.
-- import hoisted: import Mathlib.Logic.Relation
-- import hoisted: import Mathlib.Logic.Function.Basic
-- import hoisted: import Mathlib.Data.Fintype.Card

/-!
# Leaf partners and transport through endpoint slots

The only counting input is UniqueOther: each fixed point of the second
involution has exactly one other fixed point in its two-involution
component. This is the separate finite counting lemma from
OCCURRENCE-INVOLUTIONS §7.1. No periodic indexing, path lengths,
constant sheet cardinalities or graph quotients occur here.
-/
namespace PolygonDissection.LeafPairTransport

def Step {X : Type*} (C I : X → X) (x y : X) : Prop :=
  y = C x ∨ y = I x

abbrev Reach {X : Type*} (C I : X → X) :=
  Relation.ReflTransGen (Step C I)

abbrev Leaf {X : Type*} (I : X → X) := {x : X // I x = x}

def UniqueOther {X : Type*} (C I : X → X) : Prop :=
  ∀ a : Leaf I, ∃! b : Leaf I, b ≠ a ∧ Reach C I a.val b.val

theorem step_symmetric {X : Type*} (C I : X → X)
    (hC : Function.Involutive C) (hI : Function.Involutive I) :
    Symmetric (Step C I) := by
  intro a b h
  rcases h with h | h
  · left
    rw [h,hC]
  · right
    rw [h,hI]

theorem reach_symmetric {X : Type*} (C I : X → X)
    (hC : Function.Involutive C) (hI : Function.Involutive I) :
    Symmetric (Reach C I) :=
  by
    letI : Std.Symm (Step C I) := ⟨fun _ _ h => step_symmetric C I hC hI h⟩
    exact fun _ _ h => symm h

noncomputable def partner {X : Type*} (C I : X → X)
    (h : UniqueOther C I) (a : Leaf I) : Leaf I :=
  Classical.choose (h a)

theorem partner_spec {X : Type*} (C I : X → X)
    (h : UniqueOther C I) (a : Leaf I) :
    partner C I h a ≠ a ∧ Reach C I a.val (partner C I h a).val :=
  (Classical.choose_spec (h a)).1

theorem partner_eq {X : Type*} (C I : X → X)
    (h : UniqueOther C I) (a b : Leaf I)
    (hne : b ≠ a) (hr : Reach C I a.val b.val) :
    partner C I h a = b :=
  ((Classical.choose_spec (h a)).2 b ⟨hne,hr⟩).symm

theorem partner_involutive {X : Type*} (C I : X → X)
    (hC : Function.Involutive C) (hI : Function.Involutive I)
    (h : UniqueOther C I) :
    Function.Involutive (partner C I h) := by
  intro a
  have hs := partner_spec C I h a
  exact partner_eq C I h _ a (Ne.symm hs.1)
    (reach_symmetric C I hC hI hs.2)

/-- Any invariant is inherited by the partner, with no path data. -/
theorem reach_invariant {X L : Type*} (C I : X → X) (f : X → L)
    (hC : ∀ x, f (C x) = f x) (hI : ∀ x, f (I x) = f x)
    {a b : X} (hr : Reach C I a b) : f b = f a := by
  induction hr with
  | refl => rfl
  | @tail b c _ hbc ih =>
    rcases hbc with h | h
    · rw [h,hC]; exact ih
    · rw [h,hI]; exact ih

theorem map_reach {X Y : Type*} (C I : X → X) (C' I' : Y → Y)
    (p : Y → X) (hC : ∀ y, p (C' y) = C (p y))
    (hI : ∀ y, p (I' y) = I (p y))
    {a b : Y} (hr : Reach C' I' a b) : Reach C I (p a) (p b) := by
  induction hr with
  | refl => exact Relation.ReflTransGen.refl
  | @tail b c _ hbc ih =>
    apply ih.tail
    rcases hbc with h | h
    · left
      rw [h,hC]
    · right
      rw [h,hI]

/-- Lift any finite reach from the given starting slot. There is no
assumption on the size of the fibers, and no sheet construction. -/
theorem lift_reach {X Y : Type*} (C I : X → X) (C' I' : Y → Y)
    (p : Y → X) (hC : ∀ y, p (C' y) = C (p y))
    (hI : ∀ y, p (I' y) = I (p y))
    (a : Y) {b : X} (hr : Reach C I (p a) b) :
    ∃ z : Y, p z = b ∧ Reach C' I' a z := by
  induction hr with
  | refl => exact ⟨a,rfl,Relation.ReflTransGen.refl⟩
  | @tail b c _ hbc ih =>
    obtain ⟨z,hz,haz⟩ := ih
    rcases hbc with h | h
    · exact ⟨C' z,(hC z).trans (by rw [hz,h]),haz.tail (Or.inl rfl)⟩
    · exact ⟨I' z,(hI z).trans (by rw [hz,h]),haz.tail (Or.inr rfl)⟩

def mapLeaf {X Y : Type*} (I : X → X) (I' : Y → Y)
    (p : Y → X) (hfix : ∀ y, I' y = y → I (p y) = p y)
    (a : Leaf I') : Leaf I :=
  ⟨p a.val,hfix a.val a.property⟩

/-- Unique other leaves commute with a projection preserving and
reflecting leaf status. No assumption of two-element fibers is needed. -/
theorem partner_projection {X Y : Type*}
    (C I : X → X) (C' I' : Y → Y)
    (h : UniqueOther C I) (h' : UniqueOther C' I')
    (p : Y → X) (hC : ∀ y, p (C' y) = C (p y))
    (hI : ∀ y, p (I' y) = I (p y))
    (hfix : ∀ y, I' y = y ↔ I (p y) = p y)
    (a : Leaf I') :
    p (partner C' I' h' a).val =
      (partner C I h (mapLeaf I I' p (fun y => (hfix y).mp) a)).val := by
  let aa := mapLeaf I I' p (fun y => (hfix y).mp) a
  let b := partner C I h aa
  have hb := partner_spec C I h aa
  have hr : Reach C I (p a.val) b.val := hb.2
  obtain ⟨z,hz,hreach⟩ := lift_reach C I C' I' p hC hI a.val hr
  have hzfix : I' z = z := (hfix z).mpr (by rw [hz]; exact b.property)
  let zz : Leaf I' := ⟨z,hzfix⟩
  have hne : zz ≠ a := by
    intro he
    apply hb.1
    apply Subtype.ext
    change b.val = p a.val
    exact hz.symm.trans (congrArg p (congrArg Subtype.val he))
  have he := partner_eq C' I' h' a zz hne hreach
  rw [he]
  exact hz

/-- The flip of the two slots of the same edge commutes with the
partner whenever it commutes with the two input involutions.
Injectivity, not a separate component isomorphism, gives distinctness. -/
theorem partner_commutes {X : Type*} (C I V : X → X)
    (h : UniqueOther C I)
    (hVC : ∀ a, V (C a) = C (V a))
    (hVI : ∀ a, V (I a) = I (V a))
    (hinj : Function.Injective V) (a : Leaf I) :
    V (partner C I h a).val =
      (partner C I h
        (mapLeaf I I V (fun x hx => (hVI x).symm.trans (congrArg V hx)) a)).val := by
  let v := mapLeaf I I V (fun x hx => (hVI x).symm.trans (congrArg V hx))
  have hs := partner_spec C I h a
  have hne : v (partner C I h a) ≠ v a := by
    intro he
    apply hs.1
    exact Subtype.ext (hinj (congrArg Subtype.val he))
  have hr : Reach C I (v a).val (v (partner C I h a)).val :=
    map_reach C I C I V hVC hVI hs.2
  exact (congrArg Subtype.val (partner_eq C I h (v a) _ hne hr)).symm


noncomputable def componentLeaves {X : Type*} (C I : X → X)
    [Fintype (Leaf I)] (a : Leaf I) : Finset (Leaf I) := by
  classical
  exact Finset.univ.filter (fun b => Reach C I a.val b.val)

/-- The component counting theorem only needs to supply cardinality
two for the reachable fixed points. Extract its unique other leaf
without any ordered representative or enumeration of the orbit. -/
theorem uniqueOther_of_card_two {X : Type*} (C I : X → X)
    [Fintype (Leaf I)]
    (hcount : ∀ a : Leaf I, (componentLeaves C I a).card = 2) :
    UniqueOther C I := by
  classical
  intro a
  let S := componentLeaves C I a
  have ha : a ∈ S := Finset.mem_filter.mpr
    ⟨Finset.mem_univ a,Relation.ReflTransGen.refl⟩
  have hc : S.card = 2 := hcount a
  have hcard : (S.erase a).card = 1 := by
    rw [Finset.card_erase_of_mem ha,hc]
  obtain ⟨b,hb⟩ := Finset.card_eq_one.mp hcard
  have hmem : b ∈ S.erase a := by rw [hb]; simp
  have hs := Finset.mem_erase.mp hmem
  refine ⟨b,⟨hs.1,(Finset.mem_filter.mp hs.2).2⟩,?_⟩
  intro c hc'
  have hm : c ∈ S.erase a :=
    Finset.mem_erase.mpr ⟨hc'.1,Finset.mem_filter.mpr ⟨Finset.mem_univ c,hc'.2⟩⟩
  rw [hb] at hm
  exact Finset.mem_singleton.mp hm


/-- A map on the two endpoint bits commuting with bit flip is uniquely
described by the image of false. This is the exact xor convention of
the finite Assignment, not a separate direction choice. -/
theorem bit_map_xor (f : Bool → Bool)
    (h : ∀ b, f (!b) = !(f b)) (b : Bool) :
    f b = Bool.xor b (f false) := by
  cases b
  · cases hf : f false <;> simp [hf]
  · have he := h false
    cases hf : f false <;> simpa [hf] using he

/-- For an involutive pairing of leaf indices with an involutive slot
map over it, the xor bit is the same at both paired leaves. -/
theorem paired_xor_symmetric {A : Type*} (p : A → A)
    (r : A → Bool) (M : A × Bool → A × Bool)
    (hM : Function.Involutive M)
    (hform : ∀ a b, M (a,b) = (p a,Bool.xor b (r a))) :
    ∀ a, r (p a) = r a := by
  intro a
  have h0 : M (a,false) = (p a,r a) := by
    rw [hform]
    cases r a <;> rfl
  have he : M (p a,r a) = (a,false) := by
    have h := hM (a,false)
    change M (M (a,false)) = (a,false) at h
    rw [h0] at h
    exact h
  have h := congrArg Prod.snd he
  rw [hform] at h
  change Bool.xor (r a) (r (p a)) = false at h
  cases ha : r a <;> cases hp : r (p a) <;> simp_all

end PolygonDissection.LeafPairTransport
end

section
-- Source: PolygonDissection/LocalCyclicOrder.lean
-- import hoisted: import Mathlib.Data.Real.Basic
-- import hoisted: import Mathlib.Data.Fintype.BigOperators
-- import hoisted: import Mathlib.Data.Fintype.Card
-- import hoisted: import Mathlib.Data.Finset.Max
-- import hoisted: import Mathlib.Tactic.Linarith

/-!
# Local cyclic order from empty open arcs

Unbuilt standalone draft. An injective real key in an interval shorter
than one period is enough. The successor is a function, not an assumed
permutation or a pre-sorted list. Geometry supplies the two distinct rays
of the local sector and the absence of any intervening ray.
-/
noncomputable section
open scoped BigOperators

namespace PolygonDissection.LocalCyclicOrder

variable {D : Type*} [Fintype D] [Nonempty D]

def gap (P : ℝ) (a : D → ℝ) (i j : D) : ℝ :=
  a j - a i + if a j < a i then P else 0

variable (P : ℝ) (a : D → ℝ) (s : D → D)
variable (ha : Function.Injective a)
variable (hspan : ∀ i j, a i - a j < P)
variable (hfix : ∀ i, s i ≠ i)
variable (hskip : ∀ i j, ¬ (0 < gap P a i j ∧
  gap P a i j < gap P a i (s i)))

include ha hspan in
theorem gap_pos {i j : D} (hne : i ≠ j) :
    0 < gap P a i j := by
  have hne' : a i ≠ a j := fun h => hne (ha h)
  unfold gap
  rcases lt_or_gt_of_ne hne' with h | h <;>
    split_ifs <;> linarith [hspan i j]

include ha hspan hfix hskip in
/-- With no intervening key, the next ray is the immediate cyclic
successor. This proof uses only real inequalities. -/
theorem successor_injective : Function.Injective s := by
  intro i j hij
  by_contra hne
  have hij' : a i ≠ a j := fun h => hne (ha h)
  have hi : a i ≠ a (s j) := by
    intro h
    apply hfix i
    exact hij.trans (ha h).symm
  have hj : a j ≠ a (s j) := fun h => hfix j (ha h).symm
  have hp := gap_pos P a ha hspan hne
  have hq := gap_pos P a ha hspan (Ne.symm hne)
  have h1 : gap P a i (s i) ≤ gap P a i j :=
    le_of_not_gt (fun h => hskip i j ⟨hp,h⟩)
  have h2 : gap P a j (s j) ≤ gap P a j i :=
    le_of_not_gt (fun h => hskip j i ⟨hq,h⟩)
  rw [hij] at h1
  unfold gap at h1 h2
  rcases lt_or_gt_of_ne hij' with hij' | hij' <;>
    rcases lt_or_gt_of_ne hi with hi | hi <;>
    rcases lt_or_gt_of_ne hj with hj | hj <;>
    split_ifs at h1 h2 <;>
    linarith [hspan i j,hspan j i,hspan i (s j),
      hspan j (s j),hspan (s j) i,hspan (s j) j]

include ha hspan hfix hskip in
def successorEquiv : D ≃ D :=
  Equiv.ofBijective s
    (Finite.injective_iff_bijective.mp
      (successor_injective P a s ha hspan hfix hskip))

include hspan hskip in
/-- A wrap can only leave the maximum key. No minimum-key choice is
needed for the angle sum. -/
theorem wrap_max {i : D} (hi : a (s i) < a i) (j : D) :
    a j ≤ a i := by
  by_contra! h
  apply hskip i j
  unfold gap
  rw [if_neg (not_lt_of_ge h.le),if_pos hi]
  constructor <;> linarith [hspan j (s i)]

include ha hspan hfix hskip in
/-- Exactly one gap crosses the cut in the real angle representative. -/
theorem unique_wrap : ∃ M : D, ∀ i, a (s i) < a i ↔ i = M := by
  classical
  obtain ⟨M,_,hM⟩ := Finset.exists_max_image Finset.univ a Finset.univ_nonempty
  have hm : ∀ i, a i ≤ a M := fun i => hM i (Finset.mem_univ i)
  have hne : a (s M) ≠ a M := fun h => hfix M (ha h)
  have hwrap : a (s M) < a M := lt_of_le_of_ne (hm _) hne
  refine ⟨M,fun i => ⟨?_,?_⟩⟩
  · intro h
    exact ha (le_antisymm (hm i) (wrap_max P a s hspan hskip h M))
  · rintro rfl
    exact hwrap

include ha hspan hfix hskip in
/-- The sum of the local positive gaps is one full turn. The successor
permutation and unique wrap are derived rather than assumed. -/
theorem sum_gaps : (∑ i, gap P a i (s i)) = P := by
  classical
  let e := successorEquiv P a s ha hspan hfix hskip
  have hs : (∑ i, a (s i)) = ∑ i, a i := e.sum_comp a
  obtain ⟨M,hM⟩ := unique_wrap P a s ha hspan hfix hskip
  have hw : (∑ i : D, if a (s i) < a i then P else 0) = P := by
    simp_rw [hM]
    simp
  unfold gap
  rw [Finset.sum_add_distrib,Finset.sum_sub_distrib,hs,sub_self,zero_add,hw]

include ha hfix in
/-- Every nonempty successor-closed subset contains the same maximal
key. This is the finite single-cycle property in a usable form;
no orbit enumeration or cycle notation is required. -/
theorem closed_contains_wrap (M : D)
    (hM : ∀ i, a (s i) < a i ↔ i = M)
    (U : Finset D) (hU : U.Nonempty)
    (hclosed : ∀ i ∈ U, s i ∈ U) : M ∈ U := by
  classical
  obtain ⟨x,hx,hmax⟩ := Finset.exists_max_image U a hU
  have hle := hmax (s x) (hclosed x hx)
  have hne : a (s x) ≠ a x := fun h => hfix x (ha h)
  have he := (hM x).mp (lt_of_le_of_ne hle hne)
  simpa [he] using hx

end PolygonDissection.LocalCyclicOrder


namespace PolygonDissection.LocalCyclicOrder

section SkipOne
variable {X : Type*}
variable (s : X ≃ X) (keep : X → Prop) [DecidablePred keep]
variable (hfix : ∀ x, s x ≠ x)
variable (hone : ∀ x y, ¬ keep x → ¬ keep y → x = y)

include hfix hone in
/-- A vertex with a true piece corner has at most one omitted sector.
The next retained sector needs at most two rotation steps. Unbuilt draft. -/
def nextKept (x : {x : X // keep x}) : {x : X // keep x} :=
  if h : keep (s x.val) then ⟨s x.val,h⟩
  else ⟨s (s x.val),by
    by_contra hn
    exact hfix (s x.val) (hone _ _ hn h)⟩

include hfix in
theorem inverse_no_fixed : ∀ x, s.symm x ≠ x := by
  intro x h
  apply hfix x
  have hh := congrArg s h
  simpa only [Equiv.apply_symm_apply] using hh.symm

include hfix hone in
/-- The previous retained sector is obtained by the same operation on
the inverse rotation. There is no general first-return construction. -/
def keptCycle : {x : X // keep x} ≃ {x : X // keep x} where
  toFun := nextKept s keep hfix hone
  invFun := nextKept s.symm keep (inverse_no_fixed s hfix) hone
  left_inv := by
    intro x
    apply Subtype.ext
    by_cases h : keep (s x.val) <;> simp [nextKept,h,x.property]
  right_inv := by
    intro x
    apply Subtype.ext
    by_cases h : keep (s.symm x.val) <;> simp [nextKept,h,x.property]

end SkipOne

section Slots
variable {A : Type*} (s : A ≃ A)

/-- Boolean 0 is the outgoing ray of a retained sector, 1 its incoming
ray. This convention is local to a corner, not a leaf's endpoint bit. -/
def localJoin (d : A × Bool) : A × Bool :=
  if d.2 then (s d.1,false) else (s.symm d.1,true)

theorem localJoin_involutive : Function.Involutive (localJoin s) := by
  rintro ⟨a,b⟩
  cases b <;> simp [localJoin]

theorem localJoin_no_fixed (d : A × Bool) : localJoin s d ≠ d := by
  rintro h
  have hh := congrArg Prod.snd h
  rcases d with ⟨a,b⟩
  cases b <;> simp [localJoin] at hh

end Slots
end PolygonDissection.LocalCyclicOrder
end
end

section
-- Source: PolygonDissection/OrientedArea.lean
-- Modified for Lean 4.32.2 by the RegularJordan port; upstream 757b4a18, Apache-2.0.
-- import hoisted: import Mathlib.Tactic.FieldSimp
-- import hoisted: import Mathlib.Tactic.LinearCombination
-- import hoisted: import Mathlib.Algebra.BigOperators.Group.List.Basic

/-! Algebra of oriented edge sums. Draft against mathlib v4.19.0;
no geometric validity assumptions on the specialized coordinates.
Standalone until checked by Lean. -/

namespace PolygonDissection.OrientedArea

variable {K : Type*} [Field K]

abbrev Point (K : Type*) := K × K

def wedge (p q : Point K) : K := p.1 * q.2 - p.2 * q.1

def along (p d : Point K) (t : K) : Point K :=
  (p.1 + t * d.1, p.2 + t * d.2)

def delta (p q : Point K) : Point K := (p.1 - q.1, p.2 - q.2)

def linear (a b c d : K) (p : Point K) : Point K :=
  (a*p.1 + b*p.2, c*p.1 + d*p.2)

def affine (a b c d : K) (h p : Point K) : Point K :=
  (a*p.1 + b*p.2 + h.1, c*p.1 + d*p.2 + h.2)

theorem wedge_swap (p q : Point K) : wedge q p = -wedge p q := by
  unfold wedge
  ring

theorem wedge_self (p : Point K) : wedge p p = 0 := by
  unfold wedge
  ring

theorem insert_difference (p z q : Point K) :
    wedge p z + wedge z q - wedge p q = wedge (delta z p) (delta q p) := by
  unfold wedge delta
  ring

/-- A nonzero direction and a zero determinant imply scalar proportionality.
The point difference itself may be zero. -/
theorem along_exists (p d z : Point K) (hd : d.1 ≠ 0 ∨ d.2 ≠ 0)
    (hz : wedge d (delta z p) = 0) : ∃ t : K, z = along p d t := by
  change d.1 * (z.2 - p.2) - d.2 * (z.1 - p.1) = 0 at hz
  rcases hd with hx | hy
  · refine ⟨(z.1-p.1)/d.1, ?_⟩
    apply Prod.ext
    · change z.1 = p.1 + ((z.1-p.1)/d.1)*d.1
      field_simp
      <;> ring
    · change z.2 = p.2 + ((z.1-p.1)/d.1)*d.2
      field_simp
      <;> linear_combination hz
  · refine ⟨(z.2-p.2)/d.2, ?_⟩
    apply Prod.ext
    · change z.1 = p.1 + ((z.2-p.2)/d.2)*d.1
      field_simp
      <;> linear_combination -hz
    · change z.2 = p.2 + ((z.2-p.2)/d.2)*d.2
      field_simp
      <;> ring

theorem wedge_along (p d : Point K) (s t : K) :
    wedge (along p d s) (along p d t) = (t-s)*wedge p d := by
  unfold wedge along
  ring

/-- The endpoints are explicit; the list contains intermediate points.
In particular a closed chain is represented by identical endpoints. -/
def chain (p : Point K) : List (Point K) → Point K → K
  | [], q => wedge p q
  | z :: zs, q => wedge p z + chain z zs q

theorem chain_split (p q r : Point K) (xs ys : List (Point K)) :
    chain p (xs ++ q :: ys) r = chain p xs q + chain q ys r := by
  induction xs generalizing p with
  | nil => rfl
  | cons z zs ih =>
    simp only [List.cons_append, chain]
    rw [ih]
    ring

/-- Any number of intermediate points on a common affine line may be
removed, even if the two endpoints coincide or the parameters are unordered. -/
theorem chain_along (p d : Point K) (s t : K) (ts : List K) :
    chain (along p d s) (ts.map (along p d)) (along p d t) =
      wedge (along p d s) (along p d t) := by
  induction ts generalizing s with
  | nil => rfl
  | cons u us ih =>
    simp only [List.map_cons, chain]
    rw [ih]
    simp only [wedge_along]
    ring

theorem wedge_affine (a b c d : K) (h p q : Point K) :
    wedge (affine a b c d h p) (affine a b c d h q) =
      (a*d-b*c)*wedge p q +
        wedge h (linear a b c d q) - wedge h (linear a b c d p) := by
  unfold wedge affine linear
  ring

/-- The translation correction telescopes along any finite path. -/
theorem chain_affine (a b c d : K) (h p q : Point K) (xs : List (Point K)) :
    chain (affine a b c d h p) (xs.map (affine a b c d h))
      (affine a b c d h q) =
      (a*d-b*c)*chain p xs q +
        wedge h (linear a b c d q) - wedge h (linear a b c d p) := by
  induction xs generalizing p with
  | nil => exact wedge_affine a b c d h p q
  | cons z zs ih =>
    simp only [List.map_cons, chain]
    rw [wedge_affine, ih]
    ring

theorem closed_chain_affine (a b c d : K) (h p : Point K)
    (xs : List (Point K)) :
    chain (affine a b c d h p) (xs.map (affine a b c d h))
      (affine a b c d h p) = (a*d-b*c)*chain p xs p := by
  rw [chain_affine]
  ring

theorem chain_reverse (p q : Point K) (xs : List (Point K)) :
    chain q xs.reverse p = -chain p xs q := by
  induction xs generalizing p q with
  | nil => exact wedge_swap p q
  | cons z zs ih =>
    rw [List.reverse_cons]
    change chain q (zs.reverse ++ z :: []) p = -chain p (z :: zs) q
    rw [chain_split]
    simp only [chain]
    rw [ih (p := z) (q := q), wedge_swap p z]
    ring

/-- Reflection reverses the boundary order as well as the determinant. -/
theorem closed_chain_reflection (a b c d : K) (h p : Point K)
    (xs : List (Point K)) (hd : a*d-b*c = -1) :
    chain (affine a b c d h p) (xs.map (affine a b c d h)).reverse
      (affine a b c d h p) = chain p xs p := by
  rw [chain_reverse, closed_chain_affine, hd]
  ring

abbrev Edge (K : Type*) := Point K × Point K

def edges (p : Point K) : List (Point K) → Point K → List (Edge K)
  | [], q => [(p,q)]
  | z :: zs, q => (p,z) :: edges z zs q

def edgeSum (es : List (Edge K)) : K :=
  (es.map (fun e => wedge e.1 e.2)).sum

theorem edgeSum_edges (p q : Point K) (xs : List (Point K)) :
    edgeSum (edges p xs q) = chain p xs q := by
  induction xs generalizing p with
  | nil => simp [edges, edgeSum, chain]
  | cons z zs ih =>
    simp only [edges, edgeSum, List.map_cons, List.sum_cons, chain]
    exact congrArg (fun a => wedge p z + a) (ih z)

theorem edgeSum_append (es fs : List (Edge K)) :
    edgeSum (es ++ fs) = edgeSum es + edgeSum fs := by
  simp [edgeSum, List.map_append, List.sum_append]

theorem edgeSum_perm {es fs : List (Edge K)} (hp : es.Perm fs) :
    edgeSum es = edgeSum fs := by
  exact (hp.map (fun e => wedge e.1 e.2)).sum_eq

/-- Each internal edge occurrence has its own opposite occurrence. -/
def paired : List (Edge K) → List (Edge K)
  | [] => []
  | e :: es => e :: (e.2,e.1) :: paired es

theorem edgeSum_paired (es : List (Edge K)) : edgeSum (paired es) = 0 := by
  induction es with
  | nil => simp [paired, edgeSum]
  | cons e es ih =>
    change wedge e.1 e.2 + (wedge e.2 e.1 + edgeSum (paired es)) = 0
    rw [ih, wedge_swap e.1 e.2]
    ring

/-- Oriented edge multiset identity supplies the subdivision area identity.
No embedding, noncrossing, positive length, or area measure is needed. -/
theorem partition_identity (parts outer internal : List (Edge K))
    (hp : parts.Perm (outer ++ paired internal)) :
    edgeSum parts = edgeSum outer := by
  rw [edgeSum_perm hp, edgeSum_append, edgeSum_paired, add_zero]

end PolygonDissection.OrientedArea
end

section
-- Source: PolygonDissection/RayParityAlgebra.lean
-- import hoisted: import Mathlib.Data.ZMod.Basic
-- import hoisted: import Mathlib.Algebra.BigOperators.Ring.Finset
-- import hoisted: import Mathlib.Tactic.Ring

/-! Algebraic part of local ray-parity constancy.
Only the vertices on the ray's original vertical line can change their
step bits. At such a vertex the incident edge sign is determined by that
vertex, even if other vertices have the same horizontal coordinate.
The geometric sign and neighborhood construction is a separate obligation. -/

open scoped BigOperators
namespace PolygonDissection.RayParityAlgebra

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V]

/-- Full (not root-deleted) incidence; use subtraction, which equals
addition over ZMod 2. Parallel edges and loops are counted by occurrence. -/
def incidence (u v : E → V) (w : E → ZMod 2) (a : V) : ZMod 2 :=
  ∑ e, w e * ((if v e = a then 1 else 0) - (if u e = a then 1 else 0))

theorem sum_vertex_incidence (u v : E → V) (w : E → ZMod 2)
    (f : V → ZMod 2) :
    (∑ a, f a * incidence u v w a) =
      ∑ e, w e * (f (v e) - f (u e)) := by
  classical
  unfold incidence
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro e _
  calc
    (∑ a, f a * (w e * ((if v e = a then 1 else 0) -
        (if u e = a then 1 else 0)))) =
        ∑ a, w e * ((if v e = a then f a else 0) -
          (if u e = a then f a else 0)) := by
      apply Finset.sum_congr rfl
      intro a _
      split_ifs <;> ring
    _ = w e * (f (v e) - f (u e)) := by
      rw [← Finset.mul_sum, Finset.sum_sub_distrib]
      simp [eq_comm]

/-- The omitted root coordinate follows from the other incidence
coordinates. This is the bridge to the reduced incidence kernel. -/
theorem incidence_root_zero (u v : E → V) (w : E → ZMod 2)
    (r : V) (h : ∀ a, a ≠ r → incidence u v w a = 0) :
    incidence u v w r = 0 := by
  classical
  have ht : (∑ a, incidence u v w a) = 0 := by
    simpa using sum_vertex_incidence u v w (fun _ => (1 : ZMod 2))
  have hs : (∑ a, incidence u v w a) = incidence u v w r := by
    apply Finset.sum_eq_single r
    · intro a _ ha
      exact h a ha
    · simp
  exact hs.symm.trans ht

/-- Endpoint signs only need to agree at vertices where the step bit
changes. This avoids any distinct-horizontal-coordinate requirement. -/
theorem local_change_zero (u v : E → V) (w k : E → ZMod 2)
    (x g : V → ZMod 2) (heven : ∀ a, incidence u v w a = 0)
    (hu : ∀ e, x (u e) ≠ 0 → k e = g (u e))
    (hv : ∀ e, x (v e) ≠ 0 → k e = g (v e)) :
    (∑ e, w e * k e * (x (v e) - x (u e))) = 0 := by
  calc
    (∑ e, w e * k e * (x (v e) - x (u e))) =
        ∑ e, w e * (g (v e) * x (v e) - g (u e) * x (u e)) := by
      apply Finset.sum_congr rfl
      intro e _
      have h₁ : k e * x (u e) = g (u e) * x (u e) := by
        by_cases h : x (u e) = 0
        · simp [h]
        · rw [hu e h]
      have h₂ : k e * x (v e) = g (v e) * x (v e) := by
        by_cases h : x (v e) = 0
        · simp [h]
        · rw [hv e h]
      rw [mul_assoc, mul_sub, h₁, h₂]
    _ = ∑ a, (g a * x a) * incidence u v w a :=
      (sum_vertex_incidence u v w (fun a => g a * x a)).symm
    _ = 0 := by simp [heven]

/-- Compare the two positions directly using the same fixed sign k for
each edge. No enumeration of which vertices switch is needed. -/
theorem local_value_eq (u v : E → V) (w k : E → ZMod 2)
    (L₀ L₁ g : V → ZMod 2) (heven : ∀ a, incidence u v w a = 0)
    (hu : ∀ e, L₁ (u e) ≠ L₀ (u e) → k e = g (u e))
    (hv : ∀ e, L₁ (v e) ≠ L₀ (v e) → k e = g (v e)) :
    (∑ e, w e * k e * (L₁ (v e) - L₁ (u e))) =
      ∑ e, w e * k e * (L₀ (v e) - L₀ (u e)) := by
  apply sub_eq_zero.mp
  rw [← Finset.sum_sub_distrib]
  calc
    (∑ e, (w e * k e * (L₁ (v e) - L₁ (u e)) -
        w e * k e * (L₀ (v e) - L₀ (u e)))) =
      ∑ e, w e * k e *
        ((L₁ (v e) - L₀ (v e)) - (L₁ (u e) - L₀ (u e))) := by
      apply Finset.sum_congr rfl
      intro e _
      ring
    _ = 0 := local_change_zero u v w k (fun a => L₁ a - L₀ a) g heven
      (fun e h => hu e (fun eq => h (sub_eq_zero.mpr eq)))
      (fun e h => hv e (fun eq => h (sub_eq_zero.mpr eq)))

end PolygonDissection.RayParityAlgebra

end

section
-- Source: PolygonDissection/ReducedIncidence.lean
-- import hoisted: import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
-- import hoisted: import Mathlib.Tactic.Abel
-- import hoisted: import Mathlib.Tactic.Ring

/-!
# Reduced incidence on finite multigraphs

Unbuilt standalone draft against Mathlib v4.19.0.
The root coordinate is omitted from the beginning. Reachability, not a
spanning tree or a simple path, gives surjectivity.
-/

noncomputable section
open scoped BigOperators

namespace PolygonDissection.ReducedIncidence

variable {K V E : Type*} [Fintype V] [Fintype E]
  [DecidableEq V] [DecidableEq E]

def Adj (u v : E → V) (a b : V) : Prop :=
  ∃ e, (u e = a ∧ v e = b) ∨ (u e = b ∧ v e = a)

section Ring
variable [CommRing K]

def delta (r a : V) : {b : V // b ≠ r} → K :=
  fun b => if b.val = a then 1 else 0

theorem delta_root (r : V) : delta (K := K) r r = 0 := by
  funext b
  simp [delta, b.property]

def boundary (r : V) (u v : E → V) :
    (E → K) →ₗ[K] ({b : V // b ≠ r} → K) where
  toFun x := ∑ e, x e • (delta r (v e) - delta r (u e))
  map_add' x y := by
    simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' c x := by
    simp only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul, Finset.smul_sum, smul_smul]

theorem boundary_single (r : V) (u v : E → V) (e : E) :
    boundary (K := K) r u v (fun f => if f = e then 1 else 0) =
      delta r (v e) - delta r (u e) := by
  change (∑ f, (if f = e then (1 : K) else 0) •
    (delta r (v f) - delta r (u f))) = _
  rw [Finset.sum_eq_single e]
  · simp
  · intro f _ hf
    simp [hf]
  · simp

/-- Coordinate form of the reduced boundary, for comparison with the
full incidence expression used by geometric ray parity. -/
theorem boundary_apply (r : V) (u v : E → V) (x : E → K)
    (a : {b : V // b ≠ r}) :
    boundary (K := K) r u v x a =
      ∑ e, x e * ((if v e = a.val then 1 else 0) -
        (if u e = a.val then 1 else 0)) := by
  simp [boundary,delta,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,eq_comm]

theorem adjacent_difference (r : V) (u v : E → V) {a b : V}
    (h : Adj u v a b) :
    delta (K := K) r b - delta r a ∈ (LinearMap.range (boundary (K := K) r u v)) := by
  obtain ⟨e,he|he⟩ := h
  · refine ⟨fun f => if f = e then 1 else 0, ?_⟩
    rw [boundary_single, he.1, he.2]
  · have hmem : delta (K := K) r (v e) - delta r (u e) ∈
        (LinearMap.range (boundary (K := K) r u v)) :=
      ⟨fun f => if f = e then 1 else 0, boundary_single r u v e⟩
    have hn := (LinearMap.range (boundary (K := K) r u v)).neg_mem hmem
    rw [he.1, he.2, neg_sub] at hn
    exact hn

theorem reachable_difference (r : V) (u v : E → V) {a b : V}
    (h : Relation.ReflTransGen (Adj u v) a b) :
    delta (K := K) r b - delta r a ∈ (LinearMap.range (boundary (K := K) r u v)) := by
  induction h with
  | refl => simp
  | @tail b c _ hbc ih =>
    have hstep := adjacent_difference (K := K) r u v hbc
    have hh := (LinearMap.range (boundary (K := K) r u v)).add_mem hstep ih
    have he : (delta (K := K) r c - delta r b) +
        (delta r b - delta r a) = delta r c - delta r a := by abel
    rwa [he] at hh

theorem root_reachable_delta (r : V) (u v : E → V) (a : V)
    (h : Relation.ReflTransGen (Adj u v) r a) :
    delta (K := K) r a ∈ (LinearMap.range (boundary (K := K) r u v)) := by
  simpa only [delta_root, sub_zero] using reachable_difference (K := K) r u v h

theorem surjective_boundary (r : V) (u v : E → V)
    (hconn : ∀ a, Relation.ReflTransGen (Adj u v) r a) :
    Function.Surjective (boundary (K := K) r u v) := by
  intro y
  have hy : y = ∑ a : {b : V // b ≠ r}, y a • delta (K := K) r a.val := by
    funext b
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, delta]
    rw [Finset.sum_eq_single b]
    · simp
    · intro a _ hab
      have hn : b.val ≠ a.val := by
        intro h
        exact hab (Subtype.ext h.symm)
      simp [hn]
    · simp
  apply LinearMap.mem_range.mp
  rw [hy]
  exact Submodule.sum_mem _ (fun a _ =>
    (LinearMap.range (boundary (K := K) r u v)).smul_mem (y a)
      (root_reachable_delta r u v a.val (hconn a.val)))

end Ring

variable [Field K]

theorem kernel_dimension (r : V) (u v : E → V)
    (hconn : ∀ a, Relation.ReflTransGen (Adj u v) r a) :
    Module.finrank K (LinearMap.ker (boundary (K := K) r u v)) +
      Fintype.card {b : V // b ≠ r} = Fintype.card E := by
  have h := (boundary (K := K) r u v).finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr (surjective_boundary (K := K) r u v hconn),
    finrank_top, Module.finrank_fintype_fun_eq_card,
    Module.finrank_fintype_fun_eq_card] at h
  omega

theorem root_card (r : V) :
    Fintype.card {b : V // b ≠ r} + 1 = Fintype.card V := by
  have h := Fintype.card_subtype_compl (fun b : V => b = r)
  rw [Fintype.card_subtype_eq r] at h
  change Fintype.card {b : V // b ≠ r} = Fintype.card V - 1 at h
  have hn : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨r⟩
  omega

/-- The boundary label map is linear and injective once a base circuit
is fixed to zero. Its range lies in the reduced incidence kernel.
All slot geometry is confined to these two hypotheses. -/
theorem boundary_count_bound {B : Type*} [Fintype B] [DecidableEq B]
    (r : V) (u v : E → V) (b₀ : B)
    (hconn : ∀ a, Relation.ReflTransGen (Adj u v) r a)
    (p : ({b : B // b ≠ b₀} → K) →ₗ[K] (E → K))
    (hinj : Function.Injective p)
    (hker : (LinearMap.range p) ≤ (LinearMap.ker (boundary (K := K) r u v))) :
    Fintype.card B + Fintype.card V ≤ Fintype.card E + 2 := by
  have hd := kernel_dimension (K := K) r u v hconn
  have hv := root_card r
  have hb := root_card b₀
  have hp := p.finrank_range_add_finrank_ker
  rw [LinearMap.ker_eq_bot.mpr hinj, finrank_bot, add_zero,
    Module.finrank_fintype_fun_eq_card] at hp
  have hle := Submodule.finrank_mono hker
  rw [hp] at hle
  omega


/-- The planar face-parity theorem supplies an injective parametrization
of the entire kernel by the labels of the bounded faces. -/
theorem face_count_identity {F : Type*} [Fintype F]
    (r : V) (u v : E → V)
    (hconn : ∀ a, Relation.ReflTransGen (Adj u v) r a)
    (p : (F → K) →ₗ[K] (E → K))
    (hinj : Function.Injective p)
    (hker : (LinearMap.range p) = (LinearMap.ker (boundary (K := K) r u v))) :
    Fintype.card F + Fintype.card V = Fintype.card E + 1 := by
  have hd := kernel_dimension (K := K) r u v hconn
  have hv := root_card r
  have hp := p.finrank_range_add_finrank_ker
  rw [LinearMap.ker_eq_bot.mpr hinj, finrank_bot, add_zero,
    Module.finrank_fintype_fun_eq_card, hker] at hp
  omega

include K in
/-- A connected multigraph has at least |V|-1 edge occurrences. -/
theorem connected_edge_lower_bound (r : V) (u v : E → V)
    (hconn : ∀ a, Relation.ReflTransGen (Adj u v) r a) :
    Fintype.card V ≤ Fintype.card E + 1 := by
  have hd := kernel_dimension (K := K) r u v hconn
  have hv := root_card r
  omega


/-- Extension of root-deleted vertex labels by zero. -/
def extendZero (r : V) (x : {b : V // b ≠ r} → K) (a : V) : K :=
  if h : a = r then 0 else x ⟨a,h⟩

theorem extendZero_root (r : V) (x : {b : V // b ≠ r} → K) :
    extendZero r x r = 0 := by simp [extendZero]

theorem extendZero_nonroot (r : V) (x : {b : V // b ≠ r} → K)
    (a : {b : V // b ≠ r}) : extendZero r x a.val = x a := by
  simp [extendZero, a.property]

/-- The transpose incidence operation, presented without matrices. -/
def potential (r : V) (u v : E → V) :
    ({b : V // b ≠ r} → K) →ₗ[K] (E → K) where
  toFun x e := extendZero r x (v e) - extendZero r x (u e)
  map_add' x y := by
    funext e
    by_cases hu : u e = r <;> by_cases hv : v e = r <;>
      simp [extendZero, hu, hv, Pi.add_apply] <;> abel
  map_smul' c x := by
    funext e
    by_cases hu : u e = r <;> by_cases hv : v e = r <;>
      simp [extendZero, hu, hv, Pi.smul_apply, smul_eq_mul] <;> ring

theorem potential_injective (r : V) (u v : E → V)
    (hconn : ∀ a, Relation.ReflTransGen (Adj u v) r a) :
    Function.Injective (potential (K := K) r u v) := by
  intro x y hxy
  have he (e : E) :
      extendZero r x (v e) - extendZero r y (v e) =
      extendZero r x (u e) - extendZero r y (u e) := by
    have h := congrFun hxy e
    change extendZero r x (v e) - extendZero r x (u e) =
      extendZero r y (v e) - extendZero r y (u e) at h
    calc
      extendZero r x (v e) - extendZero r y (v e) =
          (extendZero r x (v e) - extendZero r x (u e)) -
          (extendZero r y (v e) - extendZero r y (u e)) +
          (extendZero r x (u e) - extendZero r y (u e)) := by abel
      _ = _ := by rw [h, sub_self, zero_add]
  have hadj {a b : V} (h : Adj u v a b) :
      extendZero r x b - extendZero r y b =
      extendZero r x a - extendZero r y a := by
    obtain ⟨e,h|h⟩ := h
    · simpa only [h.1,h.2] using he e
    · simpa only [h.1,h.2] using (he e).symm
  have hz (a : V) : extendZero r x a - extendZero r y a = 0 := by
    have h := hconn a
    induction h with
    | refl => simp [extendZero]
    | tail _ hbc ih => exact (hadj hbc).trans ih
  funext a
  have h := hz a.val
  rw [extendZero_nonroot, extendZero_nonroot] at h
  exact sub_eq_zero.mp h

/-- The potential is injective if edgewise equality of labels forces
equality with the base label. This avoids constructing a second graph's
reachability witnesses when equality propagation is already available
on geometric occurrences or slots. Unbuilt draft. -/
theorem potential_injective_of_constant (r : V) (u v : E → V)
    (hconstant : ∀ f : V → K, (∀ e, f (u e) = f (v e)) →
      ∀ a, f a = f r) :
    Function.Injective (potential (K := K) r u v) := by
  intro x y hxy
  let f : V → K := fun a => extendZero r x a - extendZero r y a
  have he (e : E) : f (u e) = f (v e) := by
    have h := congrFun hxy e
    change extendZero r x (v e) - extendZero r x (u e) =
      extendZero r y (v e) - extendZero r y (u e) at h
    dsimp [f]
    calc
      extendZero r x (u e) - extendZero r y (u e) =
          extendZero r x (v e) - extendZero r y (v e) -
          ((extendZero r x (v e) - extendZero r x (u e)) -
           (extendZero r y (v e) - extendZero r y (u e))) := by abel
      _ = _ := by rw [h, sub_self, sub_zero]
  have hz (a : V) : f a = 0 := by
    rw [hconstant f he a]
    simp [f, extendZero_root]
  funext a
  have h := hz a.val
  change extendZero r x a.val - extendZero r y a.val = 0 at h
  rw [extendZero_nonroot, extendZero_nonroot] at h
  exact sub_eq_zero.mp h

/-- A connected primal graph and a connected boundary-circuit graph on the
same edge individuals give the desired bound once local parity is supplied.
For the application K = ZMod 2, so the label differences are parity sums. -/
theorem primal_dual_bound {B : Type*} [Fintype B] [DecidableEq B]
    (r : V) (u v : E → V) (b₀ : B) (s t : E → B)
    (hconn : ∀ a, Relation.ReflTransGen (Adj u v) r a)
    (hdual : ∀ b, Relation.ReflTransGen (Adj s t) b₀ b)
    (hparity : ∀ x, boundary (K := K) r u v (potential (K := K) b₀ s t x) = 0) :
    Fintype.card B + Fintype.card V ≤ Fintype.card E + 2 := by
  apply boundary_count_bound r u v b₀ hconn (potential (K := K) b₀ s t)
    (potential_injective b₀ s t hdual)
  intro z hz
  obtain ⟨x,rfl⟩ := LinearMap.mem_range.mp hz
  exact LinearMap.mem_ker.mpr (hparity x)

end PolygonDissection.ReducedIncidence

end
end

section
-- Source: PolygonDissection/Research/LeafTransport/AlternatingLeaf.lean
-- Modified for Lean 4.32.2 by the RegularJordan port; upstream 757b4a18, Apache-2.0.
-- import hoisted: import Mathlib.GroupTheory.OrderOfElement
-- import hoisted: import Mathlib.GroupTheory.Perm.Basic
-- import hoisted: import Mathlib.GroupTheory.Perm.Finite
-- import hoisted: import Mathlib.Tactic.Ring
-- import hoisted: import Mathlib.Tactic.SplitIfs
-- import hoisted: import Mathlib.Algebra.Ring.Parity

/-!
# Evidence-carrying partner of a free edge

Research sketch (not imported by the library root).  For two involutions
`C` (fixed-point free) and `I` on a finite type, the partner of an
`I`-fixed point is reached by the explicit alternating iteration
`a, C a, I (C a), C (I (C a)), …` at its first odd `I`-fixed index.
This gives the same `UniqueOther` conclusion as the existing counting
route, but also the actual sequence of steps, hence the composite word.
-/

namespace PolygonDissection.Research.AlternatingLeaf

variable {X : Type*} (C I : X → X)

/-- `alt a n`: start at `a`, apply `C` at even steps and `I` at odd steps. -/
def alt (a : X) : ℕ → X
  | 0 => a
  | n + 1 => if n % 2 = 0 then C (alt a n) else I (alt a n)

/-- the step taken from index `n` to `n+1` -/
def stepAt (n : ℕ) : X → X := if n % 2 = 0 then C else I

theorem alt_succ (a : X) (n : ℕ) : alt C I a (n + 1) = stepAt C I n (alt C I a n) := by
  unfold stepAt; split_ifs with h <;> simp [alt, h]

theorem stepAt_involutive (hC : Function.Involutive C) (hI : Function.Involutive I)
    (n : ℕ) : Function.Involutive (stepAt C I n) := by
  unfold stepAt; split_ifs <;> assumption

theorem alt_two_mul (a : X) (k : ℕ) :
    alt C I a (2 * k) = (I ∘ C)^[k] a := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have h1 : alt C I a (2 * k + 1) = C (alt C I a (2 * k)) := by
      simp [alt, Nat.mul_mod_right]
    have h2 : alt C I a (2 * k + 2) = I (alt C I a (2 * k + 1)) := by
      simp [alt, Nat.add_mod, Nat.mul_mod_right]
    rw [show 2 * (k + 1) = 2 * k + 2 by ring, h2, h1, ih,
      Function.iterate_succ_apply']
    rfl

variable [Finite X]

/-- Some odd index is `I`-fixed. -/
theorem exists_odd_fixed (hC : Function.Involutive C) (hI : Function.Involutive I)
    (a : X) (ha : I a = a) :
    ∃ m, m % 2 = 1 ∧ I (alt C I a m) = alt C I a m := by
  classical
  have hbij : Function.Bijective (I ∘ C) := (hI.bijective).comp hC.bijective
  let σ : Equiv.Perm X := Equiv.ofBijective _ hbij
  have hp : 0 < orderOf σ := orderOf_pos σ
  obtain ⟨p, hp'⟩ : ∃ p, orderOf σ = p + 1 := ⟨orderOf σ - 1, by omega⟩
  have hσ : ∀ k (x : X), (σ ^ k) x = (I ∘ C)^[k] x := by
    intro k x
    induction k with
    | zero => rfl
    | succ k ih => rw [pow_succ', Equiv.Perm.mul_apply, ih,
        Function.iterate_succ_apply']; rfl
  have hret : alt C I a (2 * (p + 1)) = a := by
    rw [alt_two_mul C I, ← hσ, ← hp', pow_orderOf_eq_one]; rfl
  refine ⟨2 * p + 1, by omega, ?_⟩
  have h2 : alt C I a (2 * p + 2) = I (alt C I a (2 * p + 1)) := by
    simp [alt, Nat.add_mod, Nat.mul_mod_right]
  have : alt C I a (2 * p + 1) = a := by
    have h := congrArg I (show alt C I a (2 * (p + 1)) = a from hret)
    rw [show 2 * (p + 1) = 2 * p + 2 by ring, h2, hI] at h
    rw [h, ha]
  rw [this, ha]

/-- The first odd `I`-fixed index. -/
noncomputable def hit (hC : Function.Involutive C) (hI : Function.Involutive I)
    (a : X) (ha : I a = a) : ℕ := by
  classical
  exact Nat.find (exists_odd_fixed C I hC hI a ha)

theorem hit_spec (hC : Function.Involutive C) (hI : Function.Involutive I)
    (a : X) (ha : I a = a) :
    hit C I hC hI a ha % 2 = 1 ∧
      I (alt C I a (hit C I hC hI a ha)) = alt C I a (hit C I hC hI a ha) := by
  classical
  exact Nat.find_spec (exists_odd_fixed C I hC hI a ha)

theorem hit_min (hC : Function.Involutive C) (hI : Function.Involutive I)
    (a : X) (ha : I a = a) {k : ℕ} (hk : k < hit C I hC hI a ha) (hodd : k % 2 = 1) :
    I (alt C I a k) ≠ alt C I a k := by
  classical
  intro h
  exact Nat.find_min (exists_odd_fixed C I hC hI a ha) hk ⟨hodd, h⟩

/-- No `I`-fixed point strictly inside the iteration. -/
theorem interior_not_fixed (hC : Function.Involutive C) (hI : Function.Involutive I)
    (a : X) (ha : I a = a) {k : ℕ} (h0 : 0 < k) (hk : k < hit C I hC hI a ha) :
    I (alt C I a k) ≠ alt C I a k := by
  rcases Nat.even_or_odd k with ⟨j, hj⟩ | hodd
  · -- even `k`: the previous step was `I`
    intro hfix
    have hprev : alt C I a k = I (alt C I a (k - 1)) := by
      obtain ⟨r, rfl⟩ : ∃ r, k = r + 1 := ⟨k - 1, by omega⟩
      have : r % 2 = 1 := by omega
      simp [alt, this]
    have heq : alt C I a (k - 1) = alt C I a k := by
      have := congrArg I hprev; rw [hI] at this; rw [← this, hfix]
    apply hit_min C I hC hI a ha (show k - 1 < _ by omega) (by omega)
    rw [heq, hfix]
  · exact hit_min C I hC hI a ha hk (Nat.odd_iff.mp hodd)

omit [Finite X] in
/-- The iteration is symmetric about its midpoint if it returned to `a`. -/
theorem reflect (hC : Function.Involutive C) (hI : Function.Involutive I)
    (a : X) (m : ℕ) (hm : m % 2 = 1) (hback : alt C I a m = a) :
    ∀ k ≤ m, alt C I a (m - k) = alt C I a k := by
  intro k
  induction k with
  | zero => intro _; simpa only [Nat.sub_zero, alt] using hback
  | succ k ih =>
    intro hk
    have h1 := ih (by omega)
    -- alt (m-k) = stepAt (m-k-1) (alt (m-k-1))
    have hs := alt_succ C I a (m - (k + 1))
    rw [show m - (k + 1) + 1 = m - k by omega] at hs
    have hpar : stepAt C I (m - (k + 1)) = stepAt C I k := by
      unfold stepAt
      have : (m - (k + 1)) % 2 = k % 2 := by omega
      rw [this]
    rw [hpar] at hs
    have := congrArg (stepAt C I k) hs
    rw [stepAt_involutive C I hC hI k] at this
    rw [← this, h1, ← alt_succ]

theorem hit_ne (hC : Function.Involutive C) (hfree : ∀ x, C x ≠ x)
    (hI : Function.Involutive I) (a : X) (ha : I a = a) :
    alt C I a (hit C I hC hI a ha) ≠ a := by
  intro hback
  set m := hit C I hC hI a ha with hmdef
  have hm := (hit_spec C I hC hI a ha).1
  set j := m / 2
  have hj : m = 2 * j + 1 := by omega
  have hr := reflect C I hC hI a m hm hback j (by omega)
  rw [show m - j = j + 1 by omega, alt_succ] at hr
  unfold stepAt at hr
  split_ifs at hr with hpar
  · exact hfree _ hr
  · have : j % 2 = 1 := by omega
    exact hit_min C I hC hI a ha (show j < m by omega) this hr

/-- Every point reachable by `C`/`I` steps from `a` occurs in the iteration. -/
theorem reach_mem (hC : Function.Involutive C) (hI : Function.Involutive I)
    (a : X) (ha : I a = a) {b : X}
    (hr : Relation.ReflTransGen (fun x y => y = C x ∨ y = I x) a b) :
    ∃ k ≤ hit C I hC hI a ha, alt C I a k = b := by
  set m := hit C I hC hI a ha
  have hm := (hit_spec C I hC hI a ha)
  induction hr with
  | refl => exact ⟨0, Nat.zero_le _, rfl⟩
  | @tail x y _ hxy ih =>
    obtain ⟨k, hk, rfl⟩ := ih
    have hnext : ∀ k, k < m → alt C I a (k + 1) = stepAt C I k (alt C I a k) :=
      fun k _ => alt_succ C I a k
    rcases hxy with rfl | rfl
    · -- apply C
      by_cases he : k % 2 = 0
      · refine ⟨k + 1, by omega, ?_⟩
        rw [alt_succ]; unfold stepAt; rw [if_pos he]
      · obtain ⟨r, rfl⟩ : ∃ r, k = r + 1 := ⟨k - 1, by omega⟩
        refine ⟨r, by omega, ?_⟩
        rw [alt_succ]; unfold stepAt
        have : r % 2 = 0 := by omega
        rw [if_pos this, hC]
    · -- apply I
      by_cases he : k % 2 = 1
      · by_cases hkm : k = m
        · subst hkm; exact ⟨m, le_rfl, hm.2.symm⟩
        · refine ⟨k + 1, by omega, ?_⟩
          rw [alt_succ]; unfold stepAt; rw [if_neg (by omega)]
      · by_cases hk0 : k = 0
        · subst hk0; exact ⟨0, Nat.zero_le _, by simp [alt, ha]⟩
        · obtain ⟨r, rfl⟩ : ∃ r, k = r + 1 := ⟨k - 1, by omega⟩
          refine ⟨r, by omega, ?_⟩
          rw [alt_succ]; unfold stepAt
          rw [if_neg (by omega), hI]

/-- The explicit partner is the unique other reachable `I`-fixed point. -/
theorem unique_other (hC : Function.Involutive C)
    (hI : Function.Involutive I) (a : X) (ha : I a = a) {b : X} (hb : I b = b)
    (hr : Relation.ReflTransGen (fun x y => y = C x ∨ y = I x) a b) (hne : b ≠ a) :
    b = alt C I a (hit C I hC hI a ha) := by
  obtain ⟨k, hk, rfl⟩ := reach_mem C I hC hI a ha hr
  rcases Nat.eq_zero_or_pos k with rfl | h0
  · exact absurd rfl hne
  · rcases lt_or_eq_of_le hk with hlt | rfl
    · exact absurd hb (interior_not_fixed C I hC hI a ha h0 hlt)
    · rfl

end PolygonDissection.Research.AlternatingLeaf

#print axioms PolygonDissection.Research.AlternatingLeaf.hit_ne
#print axioms PolygonDissection.Research.AlternatingLeaf.unique_other

end

section
-- Source: PolygonDissection/Research/RowGraph/Banks.lean
-- import hoisted: import Mathlib.GroupTheory.Perm.Cycle.Basic
-- import hoisted: import Mathlib.Data.Real.Basic
-- import hoisted: import Mathlib.Data.Finset.Max
-- import hoisted: import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-! # Order on both banks of a straight row

The coordinate can be chosen separately on every cycle. Intervals
with the same orientation must have disjoint relative interiors.
This is used to separate a turn from the other side of its level.
Half-open intervals also give a unique owner at a subdivision point.
-/
namespace PolygonDissection.Research.RowGraph
open Equiv Equiv.Perm Finset
open scoped Classical
noncomputable section

variable {ι : Type*} {σ : Perm ι} {p : ι → ℝ} {x y : ι}

/-- A finite dynamics with at most one non-increasing step has a
single eventual cycle. In particular any invariant is constant.
Neither the step nor the key needs to be injective. -/
theorem constant_of_one_descent {X Y : Type*} [Finite X] [LinearOrder Y]
    (σ : X → X) (k : X → Y)
    (desc : ∀ a b, k (σ a) ≤ k a → k (σ b) ≤ k b → a = b)
    {Z : Sort*} (f : X → Z) (stable : ∀ x, f (σ x) = f x) (x y : X) : f x = f y := by
  classical
  letI := Fintype.ofFinite X
  have peak (a) : ∃ b, f b = f a ∧ k (σ b) ≤ k b := by
    obtain ⟨b,h,m⟩ := Finset.exists_max_image (Finset.univ.filter (fun j => f j = f a)) k
      ⟨a,Finset.mem_filter.mpr ⟨Finset.mem_univ _,rfl⟩⟩
    have e := (Finset.mem_filter.mp h).2
    exact ⟨b,e,m (σ b) (Finset.mem_filter.mpr ⟨Finset.mem_univ _,(stable b).trans e⟩)⟩
  obtain ⟨a,t,u⟩ := peak x
  obtain ⟨b,q,w⟩ := peak y
  exact t.symm.trans ((congrArg f (desc a b u w)).trans q)

theorem along_cycle [Finite ι] (xy : σ.SameCycle x y) {P : ι → Prop}
    (start : P x) (step : ∀ i, σ.SameCycle x i → P i → P (σ i)) : P y := by
  obtain ⟨n,rfl⟩ := xy.exists_nat_pow_eq
  clear xy
  induction n with
  | zero => exact start
  | succ n ih =>
    rw [pow_succ',Perm.mul_apply]
    exact step _ (sameCycle_pow_right.mpr .rfl) ih

theorem cycle_constant [Finite ι] {Z : Sort*} (f : ι → Z) (stable : ∀ i, f (σ i) = f i)
    (xy : σ.SameCycle x y) : f x = f y :=
  along_cycle xy (P := fun a => f x = f a) rfl (fun i _ h => h.trans (stable i).symm)

/-- There is a first passage across any cut separating two points
of a finite cyclic walk. -/
theorem cycle_exit [Finite ι] (xy : σ.SameCycle x y) (P : ι → Prop) (hx : P x) (hy : ¬P y) :
    ∃ z, σ.SameCycle x z ∧ P z ∧ ¬P (σ z) := by
  by_contra! none
  exact hy (along_cycle xy hx none)

def Up (σ : Perm ι) (p : ι → ℝ) (i : ι) := p i < p (σ i)
def Peak (σ : Perm ι) (p : ι → ℝ) (i : ι) := Up σ p i ∧ p (σ (σ i)) < p (σ i)

/-- Local order on each of the two sides of a row. -/
structure Banks (σ : Perm ι) (p : ι → ℝ) : Prop where
  nonzero : ∀ i, p i ≠ p (σ i)
  up : ∀ i j, σ.SameCycle i j → Up σ p i → Up σ p j →
    p i < p (σ j) → p j < p (σ i) → i = j
  down : ∀ i j, σ.SameCycle i j → p (σ i) < p i → p (σ j) < p j →
    p (σ i) < p j → p (σ j) < p i → i = j

namespace Banks
variable (h : Banks σ p)
include h

theorem neg : Banks σ (-p) := by
  constructor
  · simpa using h.nonzero
  · simp only [Up,Pi.neg_apply,neg_lt_neg_iff]
    exact fun i j e a b c d => h.down i j e a b d c
  · simp only [Pi.neg_apply,neg_lt_neg_iff]
    exact fun i j e a b c d => h.up i j e a b d c

variable [Finite ι]

/-- After a peak the walk stays in the closed lower half-line.
An incoming step reaching the peak from below is the peak step itself. -/
theorem peak_bound (top : Peak σ p x) (xy : σ.SameCycle x y) :
    p y < p (σ x) ∧ p (σ y) ≤ p (σ x) ∨ y = σ x := by
  let P := fun z => p z < p (σ x) ∧ p (σ z) ≤ p (σ x) ∨ z = σ x
  have bound (i) (same : σ.SameCycle x i) (low : p i < p (σ x)) : P i := by
    left
    refine ⟨low,le_of_not_gt ?_⟩
    intro hi
    have eq := h.up x i same top.1 (low.trans hi) (top.1.trans hi) low
    exact hi.ne (congrArg (fun j => p (σ j)) eq)
  apply along_cycle xy (P := P) (Or.inl ⟨top.1,le_rfl⟩)
  rintro i same (⟨low,le⟩|rfl)
  · rcases le.lt_or_eq with lt|eq
    · exact bound _ (sameCycle_apply_right.mpr same) lt
    exact Or.inr (congrArg σ (h.up x i same top.1 (low.trans_eq eq.symm)
      (top.1.trans_eq eq.symm) low).symm)
  · exact bound _ (sameCycle_apply_right.mpr same) top.2

theorem peak_unique (xy : σ.SameCycle x y) (tx : Peak σ p x) (ty : Peak σ p y) : x = y := by
  have bound (a b : ι) (ab : σ.SameCycle a b) (ha : Peak σ p a) :
      p (σ b) ≤ p (σ a) := by
    rcases h.peak_bound ha ab with ⟨_,le⟩|rfl
    · exact le
    · exact ha.2.le
  exact h.up _ _ xy tx.1 ty.1 (tx.1.trans_le (bound y x xy.symm ty))
    (ty.1.trans_le (bound x y xy tx))

theorem peak_exists (a : ι) : ∃ i, σ.SameCycle a i ∧ Peak σ p i := by
  letI := Fintype.ofFinite ι
  let S := univ.filter (σ.SameCycle a)
  obtain ⟨j,hj,hi⟩ := S.exists_max_image p ⟨a,mem_filter.mpr ⟨mem_univ _,.rfl⟩⟩
  have sj := (mem_filter.mp hj).2
  have prev : σ.SameCycle a (σ.symm j) := sameCycle_inv_apply_right.mpr sj
  have left := lt_of_le_of_ne (hi _ (mem_filter.mpr ⟨mem_univ _,prev⟩))
    (show p (σ.symm j) ≠ p j by simpa only [apply_symm_apply] using h.nonzero (σ.symm j))
  have right := lt_of_le_of_ne (hi _ (mem_filter.mpr
    ⟨mem_univ _,sameCycle_apply_right.mpr sj⟩)) (h.nonzero j).symm
  exact ⟨_,prev,by simpa only [Peak,Up,apply_symm_apply] using And.intro left right⟩

theorem step_at_peak (t : Peak σ p x) (xy : σ.SameCycle x y) :
    p y ≤ p (σ x) ∧ (p y = p (σ x) ↔ y = σ x) := by
  rcases h.peak_bound t xy with ⟨lt,_⟩|rfl
  · exact ⟨lt.le,fun e => (lt.ne e).elim,fun e => congrArg p e⟩
  · exact ⟨le_rfl,by simp⟩

/-- The exact two turn positions. The step before each is uniquely
determined, so a turn is identified by an occurrence, not just by a point. -/
theorem turns (a : ι) :
    ∃ j k, σ.SameCycle a j ∧ σ.SameCycle a k ∧ j ≠ k ∧ Peak σ p j ∧ Peak σ (-p) k ∧
      ∀ i, σ.SameCycle a i → ((Up σ p i ≠ Up σ p (σ i)) ↔ i = j ∨ i = k) := by
  obtain ⟨j,hj,tj⟩ := h.peak_exists a
  obtain ⟨k,hk,tk⟩ := h.neg.peak_exists a
  have down : ∀ i, Peak σ (-p) i ↔ p (σ i) < p i ∧ Up σ p (σ i) := by simp [Peak,Up]
  refine ⟨j,k,hj,hk,fun e => (not_le.mpr tj.1) (e.symm ▸ ((down k).mp tk).1.le),tj,tk,?_⟩
  intro i hi
  constructor
  · intro flip
    rcases lt_or_gt_of_ne (h.nonzero i) with up|dn
    · have ne : ¬Up σ p (σ i) := fun hu => flip (propext ⟨fun _ => hu,fun _ => up⟩)
      exact .inl (h.peak_unique (hi.symm.trans hj)
        ⟨up,lt_of_le_of_ne (le_of_not_gt ne) (h.nonzero _).symm⟩ tj)
    · have up : Up σ p (σ i) := by
        apply Classical.byContradiction
        intro bad
        exact flip (propext ⟨fun e => (not_le.mpr dn e.le).elim,fun e => (bad e).elim⟩)
      exact .inr (h.neg.peak_unique (hi.symm.trans hk) ((down i).mpr ⟨dn,up⟩) tk)
  · rintro (rfl|rfl) e
    · exact not_le.mpr tj.2 ((iff_of_eq e).mp tj.1).le
    · exact not_le.mpr ((down _).mp tk).1 ((iff_of_eq e).mpr ((down _).mp tk).2).le

/-- Each bank partitions the common interval. Left endpoints are
included and right endpoints excluded on both banks. -/
theorem partition (xy : σ.SameCycle x y) {t : ℝ} (hx : p x ≤ t) (hy : t < p y) :
    (∃! i, σ.SameCycle x i ∧ p i ≤ t ∧ t < p (σ i)) ∧
    (∃! j, σ.SameCycle x j ∧ p (σ j) ≤ t ∧ t < p j) := by
  obtain ⟨i,hi,a,b⟩ := cycle_exit xy (fun u => p u ≤ t) hx (not_le.mpr hy)
  obtain ⟨j,hj,c,d⟩ := cycle_exit xy.symm (fun u => t < p u) hy (not_lt.mpr hx)
  replace b := lt_of_not_ge b
  replace d := le_of_not_gt d
  have j' := xy.trans hj
  refine ⟨⟨i,⟨hi,a,b⟩,?_⟩,⟨j,⟨j',d,c⟩,?_⟩⟩
  · rintro k ⟨hk,e,f⟩
    exact h.up _ _ (hk.symm.trans hi) (e.trans_lt f) (a.trans_lt b) (e.trans_lt b) (a.trans_lt f)
  · rintro k ⟨hk,e,f⟩
    exact h.down _ _ (hk.symm.trans j') (e.trans_lt f) (d.trans_lt c) (e.trans_lt c) (d.trans_lt f)

end Banks
end
end PolygonDissection.Research.RowGraph
end

section
-- Source: PolygonDissection/Research/RowGraph/ChordSum.lean
-- import hoisted: import Mathlib.GroupTheory.Perm.Cycle.Basic
-- import hoisted: import Mathlib.Data.Real.Basic
-- import hoisted: import Mathlib.Algebra.BigOperators.Ring.Finset
-- import hoisted: import Mathlib.Tactic.Linarith

/-! # A discrete Stokes identity on the triangle of chords

Suppose A i j measures a change along side j as seen from vertex i,
setting the two incident entries to zero. Away from adjacent sides
the two first differences agree. Sum their discrepancy over one
triangle of the matrix, with the cycle cut at any chosen base point.
-/
namespace PolygonDissection.Research.RowGraph.Secant
open Equiv Equiv.Perm Finset
open scoped Classical BigOperators
noncomputable section

variable {X : Type*} [Fintype X] {σ : Perm X}
    (cyc : σ.IsCycleOn (↑(univ : Finset X))) (b : X)
include cyc

/-- Number a cycle starting at b. -/
theorem numbering :
    ∃ r : X → ℕ, Function.Injective r ∧ r b = 0 ∧
      (∀ x, σ x = b → r x + 1 = Fintype.card X) ∧
      (∀ x, σ x ≠ b → r (σ x) = r x + 1) ∧ ∀ x, r x < Fintype.card X := by
  choose r small pow using fun x : X => cyc.exists_pow_eq (mem_univ b) (mem_univ x)
  have value {n : ℕ} (hn : n < (univ : Finset X).card) : r ((σ ^ n) b) = n := by
    have h := (cyc.pow_apply_eq_pow_apply (mem_univ b)).mp (pow ((σ ^ n) b))
    unfold Nat.ModEq at h
    exact (Nat.mod_eq_of_lt (small _)).symm.trans (h.trans (Nat.mod_eq_of_lt hn))
  have h (x) : (σ ^ (r x + 1)) b = σ x := by rw [pow_succ',mul_apply,pow]
  have pos := card_pos.mpr (show (univ : Finset X).Nonempty from ⟨b,mem_univ _⟩)
  refine ⟨r,fun x y e => (pow x).symm.trans (by rw [e,pow]),by simpa using value pos,?_,?_,?_⟩
  · intro x eq
    have := Nat.le_of_dvd (Nat.succ_pos _) ((cyc.pow_apply_eq (mem_univ b)).mp ((h x).trans eq))
    rw [← card_univ]
    exact le_antisymm (small x) this
  · intro x ne
    rw [← h x]
    apply value
    exact lt_of_le_of_ne (small x) (fun e => ne ((h x).symm.trans (e ▸ cyc.pow_card_apply (mem_univ b))))
  simpa using small

/-- A skew sign matrix of the linear order obtained by cutting
the cycle. Only its values along the diagonal bands matter. -/
theorem cut_sign (ne : ∀ i, σ i ≠ i) :
    ∃ k : X → X → ℝ, (∀ i j, k i j = -k j i) ∧
      (∀ i, k i (σ i) = if σ i = b then -1 else 1) ∧
      ∀ i j, i ≠ j → i ≠ σ j → k i j - k (σ.symm i) j = if i = b then 2 else 0 := by
  obtain ⟨r,inj,rb,last,step,small⟩ := numbering cyc b
  let k (i j : X) : ℝ := if r i < r j then 1 else if r j < r i then -1 else 0
  refine ⟨k,fun i j => ?_,fun i => ?_,fun i j a c => ?_⟩
  · rcases lt_trichotomy (r i) (r j) with lt|eq|gt
    · simp [k,lt,lt.asymm]
    · simp [k,eq]
    simp [k,gt,gt.asymm]
  · by_cases e : σ i = b
    · have z := inj.ne (ne i)
      rw [e] at z
      have v : r b < r i := by omega
      simp [k,e,v,v.asymm]
    simp [k,e,step i e]
  · have u := inj.ne a
    have v := inj.ne (show σ.symm i ≠ j from mt σ.symm_apply_eq.mp c)
    have t := σ.apply_symm_apply i
    by_cases e : i = b
    · have l := last (σ.symm i) (t.trans e)
      have := small j
      have hi : r i < r j := by rw [e,rb] at u ⊢; omega
      have hj : r j < r (σ.symm i) := by omega
      unfold k
      rw [if_pos hi,if_neg hj.asymm,if_pos hj,if_pos e,sub_neg_eq_add,one_add_one_eq_two]
    have h := step (σ.symm i) (by rwa [t])
    rw [t] at h
    simp only [k,if_neg e,show (r i < r j) = (r (σ.symm i) < r j) from propext (by omega),
      show (r j < r i) = (r j < r (σ.symm i)) from propext (by omega),sub_self]

omit cyc in
theorem skew_sum (k a : X → X → ℝ) (skew : ∀ i j, k i j = -k j i)
    (sym : ∀ i j, a i j = a j i) : ∑ i, ∑ j, k i j * a i j = 0 := by
  have h : ∑ i, ∑ j, k i j * a i j = -(∑ i, ∑ j, k i j * a i j) := by
    conv_lhs => rw [sum_comm]
    simp only [← sum_neg_distrib]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ =>
      by rw [skew j i,sym j i,neg_mul]
  linarith

/-- Sum of the turns at the vertices from a single fan of angles. -/
theorem chord_sum (ne : ∀ i, σ i ≠ i) (A : X → X → ℝ) (t : X → ℝ)
    (zero : ∀ i, A i i = 0) (step : ∀ i, A (σ i) i = 0)
    (sym : ∀ i j, A i j - A (σ i) j - (if σ i = j then t j else 0) =
      A j i - A (σ j) i - (if σ j = i then t i else 0)) :
    ∑ i, t i = 2 * (t b + ∑ j, A b j) := by
  obtain ⟨k,anti,edge,cut⟩ := cut_sign cyc b ne
  have s := skew_sum k _ anti sym
  simp only [mul_sub,sum_sub_distrib] at s
  have h : (∑ i, ∑ j, k i j * A i j) - (∑ i, ∑ j, k i j * A (σ i) j) =
      2 * ∑ j, A b j := by
    rw [← Equiv.sum_comp σ.symm (fun i => ∑ j, k i j * A (σ i) j)]
    simp only [Equiv.apply_symm_apply,← sum_sub_distrib,← sub_mul]
    rw [sum_comm,mul_sum]
    apply sum_congr rfl
    intro j _
    refine Eq.trans ?_ (show (∑ i, if i = b then 2*A i j else 0) = _ by simp)
    apply sum_congr rfl
    intro i _
    by_cases a : i = j
    · simp [a,zero]
    by_cases c : i = σ j
    · simp [c,step]
    rw [cut i j a c,ite_mul,zero_mul]
  have g (i) : (∑ j, k i j * (if σ i = j then t j else 0)) =
      t (σ i) - (if σ i = b then 2*t b else 0) := by
    simp only [mul_ite,mul_zero,sum_ite_eq,mem_univ,if_true,edge]
    split
    · next e => rw [e];linarith
    simp
  rw [h,sum_congr rfl (fun i _ => g i)] at s
  rw [sum_sub_distrib,Equiv.sum_comp,Equiv.sum_comp σ (fun i => if i = b then 2*t b else 0)] at s
  simp only [sum_ite_eq',mem_univ,if_true] at s
  linarith

end
end PolygonDissection.Research.RowGraph.Secant
end

section
-- Source: PolygonDissection/Research/RowGraph/Incidence.lean
-- import hoisted: import Mathlib.Topology.LocallyFinite
-- import hoisted: import Mathlib.Topology.LocallyConstant.Basic

/-! # Constant incidence on a connected stratum of a closed family

Near any point, indices in a locally finite closed family can only
disappear. If proper containment of two incidence sets is impossible,
the sets of indices are constant on each connected stratum. The
two-sheet case identifies entire closed cells from their open parts.
-/
namespace PolygonDissection.Research.RowGraph.Incidence
open Set Filter
open scoped Classical Topology
variable {D X : Type*} [TopologicalSpace X] {C : D → Set X} {S V : Set X}

theorem near (lf : LocallyFinite C) (cl : ∀ i, IsClosed (C i)) (x : X) :
    ∀ᶠ y in nhds x, ∀ i, y ∈ C i → x ∈ C i :=
  Eventually.mono (lf.iInter_compl_mem_nhds cl x) fun _ h i hy =>
    by_contra fun no => mem_iInter₂.mp h i no hy

theorem constant (lf : LocallyFinite C) (cl : ∀ i, IsClosed (C i))
    (conn : IsPreconnected S)
    (anti : ∀ x ∈ S, ∀ y ∈ S, (∀ i, y ∈ C i → x ∈ C i) → ∀ i, x ∈ C i → y ∈ C i)
    {x y : X} (m : x ∈ S) (n : y ∈ S) (i : D) (h : x ∈ C i) : y ∈ C i := by
  let f (p : S) := {j | p.val ∈ C j}
  letI := isPreconnected_iff_preconnectedSpace.mp conn
  have t : IsLocallyConstant f := by
    rw [IsLocallyConstant.iff_exists_open]
    intro p
    obtain ⟨U,sub,op,g⟩ := mem_nhds_iff.mp (near lf cl p.val)
    refine ⟨Subtype.val ⁻¹' U,op.preimage continuous_subtype_val,g,?_⟩
    intro q k
    exact Set.ext fun j => ⟨sub k j,anti _ p.property _ q.property (sub k) j⟩
  exact (Set.ext_iff.mp (t.apply_eq_of_preconnectedSpace ⟨x,m⟩ ⟨y,n⟩) i).mp h

theorem twins {L : Type*} (V : Set X) (C : D → Set X) (owner : D → L)
    (lf : LocallyFinite C) (conn : ∀ i, IsPreconnected (C i \ V))
    (non : ∀ i, (C i \ V).Nonempty) (reg : ∀ i, closure (C i \ V) = C i)
    (pair : ∀ i, ∀ x ∈ C i \ V, ∃ j, owner j ≠ owner i ∧ x ∈ C j ∧ ∀ k, x ∈ C k → k = i ∨ k = j) :
    ∃ t : D → D, Function.Involutive t ∧ ∀ i, t i ≠ i ∧ C (t i) = C i ∧ owner (t i) ≠ owner i := by
  have cl (i) : IsClosed (C i) := (reg i) ▸ isClosed_closure
  have grow (i j) (x) (m : x ∈ C i \ V) (e : x ∈ C j) : C i ⊆ C j := by
    rw [← reg i]
    apply closure_minimal _ (cl j)
    refine fun y n => constant lf cl (conn i) ?_ m n j e
    intro u a v b small k ku
    obtain ⟨s,_,_,only⟩ := pair i u a
    obtain ⟨t,d,g,_⟩ := pair i v b
    have h := (only t (small t g)).resolve_left fun z => d (congrArg owner z)
    rcases only k ku with rfl|rfl
    · exact b.1
    rwa [← h]
  choose x h using non
  choose t d belongs only using fun i => pair i (x i) (h i)
  have eq (i) : C (t i) = C i :=
    (grow (t i) i _ ⟨belongs i,(h i).2⟩ (h i).1).antisymm
      (grow i (t i) _ (h i) (belongs i))
  refine ⟨t,fun i => ?_,fun i => ⟨fun e => d i (congrArg owner e),eq i,d i⟩⟩
  exact ((only (t i) i (by rw [← eq i]; exact (h (t i)).1)).resolve_left
    fun h => d i (congrArg owner h.symm)).symm

end PolygonDissection.Research.RowGraph.Incidence
end

section
-- Source: PolygonDissection/Research/RowGraph/Matching.lean
-- Modified for Lean 4.32.2 by the RegularJordan port; upstream 757b4a18, Apache-2.0.
-- import hoisted: import Mathlib.Data.ZMod.Basic
-- import hoisted: import Mathlib.NumberTheory.Real.Irrational
-- import hoisted: import Mathlib.Algebra.Field.ZMod
-- import hoisted: import Mathlib.Algebra.CharP.Two
-- import hoisted: import Mathlib.GroupTheory.Perm.Cycle.Basic
-- import hoisted: import Mathlib.SetTheory.Cardinal.Order
-- import hoisted: import Mathlib.Logic.Equiv.Sum
-- import hoisted: import Mathlib.Logic.Equiv.Prod

/-! # Enumerating pairs and orienting two perfect matchings

Two involutions without fixed points always admit a simultaneous
two-colouring, even on an infinite set. Their product has two
opposite orbits on each alternating component.
The last two tests concern the paired signs and two length scales.
-/
namespace PolygonDissection.Research.RowGraph
open Equiv Equiv.Perm Finset
open scoped Classical BigOperators
noncomputable section

abbrev Bit := ZMod 2
abbrev Occ (E : Type*) := E × Bool

def mate (i : Occ E) : Occ E := (i.1,!i.2)

@[simp] theorem mate_twice (i : Occ E) : mate (mate i) = i := by simp [mate]
theorem mate_ne (i : Occ E) : mate i ≠ i := by rcases i with ⟨e,b⟩; cases b <;> simp [mate]

variable {X : Type*}

/-- An alternating walk of even length cannot join the ends of
one of the two matched edges. Strip the first and last moves. -/
theorem no_even_return (a b : X → X) (ha : Function.Involutive a) (hb : Function.Involutive b)
    (fa : ∀ x, a x ≠ x) (fb : ∀ x, b x ≠ x) (x : X) (n : ℕ) :
    (b ∘ a)^[n] x ≠ a x := by
  induction n using Nat.twoStepInduction generalizing x with
  | zero => exact (fa x).symm
  | one => exact fb _
  | more n ih _ =>
    intro eq
    rw [Function.iterate_succ_apply,Function.iterate_succ_apply'] at eq
    change b (a _) = a x at eq
    have hi := congrArg a (congrArg b eq)
    rw [hb,ha] at hi
    exact ih _ hi

/-- A double cover trivializes as soon as one point in each pair
has been distinguished. The given choice fixes the Boolean labels. -/
theorem matching_equiv (p : X → X) (inv : Function.Involutive p) (P : X → Prop)
    (rev : ∀ x, P (p x) ↔ ¬P x) :
    ∃ g : Occ {x // P x} ≃ X, ∀ x,
      g (x,false) = x.val ∧ g (x,true) = p x.val := by
  let e : {x // P x} ≃ {x // ¬P x} :=
    (inv.toPerm p).subtypeEquiv (fun x => by
      change P x ↔ ¬P (p x)
      rw [rev,not_not])
  exact ⟨(Equiv.prodComm _ _).trans ((Equiv.boolProdEquivSum _).trans
    ((Equiv.sumCongr (Equiv.refl _) e).trans (Equiv.sumCompl P))), fun _ => ⟨rfl,rfl⟩⟩

/-- Either matching interchanges the two orbits of the product.
Stating the result for arbitrary types accommodates infinite paths. -/
theorem alternating_coloring (a b : X → X)
    (ha : Function.Involutive a) (hb : Function.Involutive b)
    (fa : ∀ x, a x ≠ x) (fb : ∀ x, b x ≠ x) :
    ∃ d : X → Bool, (∀ x, d (a x) = !d x) ∧ (∀ x, d (b x) = !d x) := by
  let τ : Perm X := (ha.toPerm a).trans (hb.toPerm b)
  let π : X → Quotient (SameCycle.setoid τ) := Quotient.mk _
  letI : LinearOrder (Quotient (SameCycle.setoid τ)) := WellOrderingRel.isWellOrder.linearOrder
  have ne (x) : π x ≠ π (a x) := by
    intro eq
    obtain ⟨n,en⟩ : τ.SameCycle x (a x) := Quotient.exact eq
    rcases n with n|n
    · rw [Int.ofNat_eq_coe,zpow_natCast,Perm.coe_pow] at en
      exact no_even_return a b ha hb fa fb x n en
    rw [zpow_negSucc,inv_eq_iff_eq] at en
    rw [Perm.coe_pow] at en
    exact no_even_return a b ha hb fa fb (a x) (n+1) (en.symm.trans (ha x).symm)
  have step (x) : π (b (a x)) = π x :=
    Quotient.sound (show τ.SameCycle (τ x) x from sameCycle_apply_left.mpr .rfl)
  let c := fun x => decide (π x < π (a x))
  have flip (x) : c (a x) = !c x := by
    rcases lt_or_gt_of_ne (ne x) with lt|gt
    · simp [c,ha x,lt,not_lt.mpr lt.le]
    simp [c,ha x,gt,not_lt.mpr gt.le]
  refine ⟨c,flip,fun x => ?_⟩
  have same (y) : c (b (a y)) = c y := by
    have t := step (a (b (a y)))
    rw [ha,hb] at t
    simp only [c,step,t.symm]
  simpa only [ha x] using (same (a x)).trans (flip x)

universe u
/-- Select one representative per two-cycle. The enumeration intertwines
the actual partner with the Boolean flip, leaving distinct pairs distinct. -/
theorem enumerate {X : Type u} [Finite X] (p : X → X)
    (inv : Function.Involutive p) (free : ∀ x, p x ≠ x) :
    ∃ E : Type u, Finite E ∧ ∃ g : Occ E ≃ X, ∀ i, g (mate i) = p (g i) := by
  obtain ⟨d,h,_⟩ := alternating_coloring p p inv inv free free
  obtain ⟨g,e⟩ := matching_equiv p inv (fun x => d x = true) (by simp [h])
  refine ⟨_,inferInstance,g,?_⟩
  rintro ⟨x,_|_⟩ <;> simp [mate,(e x).1,(e x).2,inv _]

/-- Multiply one contribution per matched pair. A side colouring is
enough, so that we need no choice of an order around the cycle. -/
theorem paired_product [Fintype X] {F : Type*} [CommMonoid F] (m : X → X) (inv : Function.Involutive m)
    (col : X → Bool) (rev : ∀ x, col (m x) = !col x) (z : X → F) :
    (∏ x, z x) = ∏ x, if col x then z x * z (m x) else 1 := by
  let π := inv.toPerm m
  let v := fun x => if col x then 1 else z x
  have e : (∏ x, v x) = ∏ x, v (m x) := (Equiv.prod_comp π v).symm
  calc
    _ = (∏ x, if col x then z x else 1) * ∏ x, v x := by
      rw [← prod_mul_distrib]
      exact prod_congr rfl (fun x _ => by cases h : col x <;> simp [h,v])
    _ = _ := by
      rw [e,← prod_mul_distrib]
      exact prod_congr rfl (fun x _ => by cases h : col x <;> simp [v,rev,h])

def sign (a : Bit) : ℤ := if a = 0 then 1 else -1

theorem cancel_sign (x y a b : Bit) (h : 1 + a + b = x + y) :
    sign x * sign a + sign y * sign b = 0 := by
  revert x y a b; decide

theorem separate {α : ℝ} (irr : Irrational α) {x y : ℤ}
    (h : (x : ℝ) + (y : ℝ) * α = 0) : x = 0 ∧ y = 0 := by
  have hy : y = 0 := by
    by_contra ne
    exact ((irr.intCast_mul ne).intCast_add x).ne_zero h
  exact ⟨by simpa [hy] using h,hy⟩

end
end PolygonDissection.Research.RowGraph
end

section
-- Source: PolygonDissection/Research/RowGraph/RelativeCuts.lean
-- Modified for Lean 4.32.2 by the RegularJordan port; upstream 757b4a18, Apache-2.0.
-- import hoisted: import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
-- import hoisted: import Mathlib.LinearAlgebra.Matrix.BilinearForm

/-! # Relative cuts of two graphs on the same edge set

Potentials on one graph vanish at *all* prescribed vertices. The
other graph need only provide a specified family of tests. This
works over arbitrary fields and allows loops and parallel edges. -/
namespace PolygonDissection.Research.RowGraph
open Finset LinearMap
open Function (Injective)
open scoped Classical
noncomputable section

variable {K X Y E : Type*} [Field K] [Fintype E]

/-- The two support sizes add to at most the number of edges. At
equality the tests detect exactly the prescribed potentials. -/
theorem orthogonal_range (A : Finset X) (B : Finset Y)
    (f : (A → K) →ₗ[K] (E → K)) (g : (B → K) →ₗ[K] (E → K))
    (hf : Injective f) (hg : Injective g)
    (orth : ∀ p q, ∑ e, f p e * g q e = 0) :
    A.card + B.card ≤ Fintype.card E ∧
    (A.card + B.card = Fintype.card E → ∀ w : E → K,
      (∀ q, ∑ e, w e * g q e = 0) → ∃ p, f p = w) := by
  let D := (1 : Matrix E E K).toBilin'
  have dot (x y : E → K) : D y x = ∑ e, x e * y e := by
    unfold D
    rw [Matrix.toBilin'_apply',Matrix.one_mulVec,dotProduct_comm]
    rfl
  have nd : D.Nondegenerate := Matrix.nondegenerate_toBilin'_iff.mpr
    (Matrix.nondegenerate_of_det_ne_zero (by simp))
  have refl : D.IsRefl := by
    intro x y h
    rw [dot] at h ⊢
    simpa only [mul_comm] using h
  have mem (w : E → K) (t : ∀ q, ∑ e, w e * g q e = 0) :
      w ∈ D.orthogonal (LinearMap.range g) := by
    rintro _ ⟨q,rfl⟩
    exact (dot w _).trans (t q)
  have sub : LinearMap.range f ≤ D.orthogonal (LinearMap.range g) := by
    rintro _ ⟨p,rfl⟩
    exact mem _ (orth p)
  have rank := D.finrank_add_finrank_orthogonal refl (LinearMap.range g)
  rw [D.orthogonal_top_eq_bot nd,inf_bot_eq,finrank_bot,add_zero,
    finrank_range_of_inj hg,Module.finrank_fintype_fun_eq_card,
    Module.finrank_fintype_fun_eq_card,Fintype.card_coe] at rank
  have le := Submodule.finrank_mono sub
  rw [finrank_range_of_inj hf,Module.finrank_fintype_fun_eq_card,Fintype.card_coe] at le
  refine ⟨by omega,fun eq w t => ?_⟩
  have same := Submodule.eq_of_le_of_finrank_le sub (by
    rw [finrank_range_of_inj hf,Module.finrank_fintype_fun_eq_card,Fintype.card_coe]
    omega)
  exact show w ∈ LinearMap.range f from same.symm ▸ mem w t

namespace RelativeCut

def pad (A : Finset X) (p : A → K) (x : X) : K :=
  if h : x ∈ A then p ⟨x,h⟩ else 0

theorem off (A : Finset X) (p : A → K) : ∀ x ∉ A, pad A p x = 0 :=
  fun _ h => dif_neg h

def diff (A : Finset X) (s t : E → X) : (A → K) →ₗ[K] (E → K) where
  toFun p e := pad A p (s e) - pad A p (t e)
  map_add' x y := by
    funext i
    simp only [pad,Pi.add_apply]
    split_ifs <;> ring
  map_smul' a x := by
    funext i
    simp only [pad,Pi.smul_apply,smul_eq_mul,RingHom.id_apply]
    split_ifs <;> ring

omit [Fintype E] in
theorem injective (A : Finset X) (s t : E → X)
    (pin : ∃ x, x ∉ A)
    (conn : ∀ p : X → K, (∀ e, p (s e) = p (t e)) → ∀ i j, p i = p j) :
    Injective (diff (K := K) A s t) := by
  obtain ⟨x,hx⟩ := pin
  apply LinearMap.ker_eq_bot.mp
  rw [LinearMap.ker_eq_bot']
  intro p hp
  have h := conn (pad A p) fun e => sub_eq_zero.mp (congrFun hp e)
  ext i
  simpa [pad,i.property,hx] using h i.val x

/-- No planarity, orientability or embedding is required. The connectedness
hypotheses are just the universal property of edge-constant functions. -/
theorem duality (A : Finset X) (B : Finset Y) (s t : E → X) (u v : E → Y)
    (a : ∃ x, x ∉ A) (b : ∃ y, y ∉ B)
    (c : ∀ p : X → K, (∀ e, p (s e) = p (t e)) → ∀ i j, p i = p j)
    (d : ∀ q : Y → K, (∀ e, q (u e) = q (v e)) → ∀ i j, q i = q j)
    (orth : ∀ (p : X → K) (q : Y → K), (∀ i ∉ A, p i = 0) → (∀ j ∉ B, q j = 0) →
      ∑ e, (p (s e) - p (t e)) * (q (u e) - q (v e)) = 0) :
    A.card + B.card ≤ Fintype.card E ∧
    (A.card + B.card = Fintype.card E → ∀ w : E → K,
      (∀ q : Y → K, (∀ j ∉ B, q j = 0) →
        ∑ e, w e * (q (u e) - q (v e)) = 0) →
      ∃ p : X → K, (∀ i ∉ A, p i = 0) ∧ ∀ e, p (s e) - p (t e) = w e) := by
  obtain ⟨le,sat⟩ := orthogonal_range A B _ _ (injective A s t a c) (injective B u v b d)
    fun p q => orth _ _ (off A p) (off B q)
  refine ⟨le,?_⟩
  intro eq w test
  obtain ⟨p,h⟩ := sat eq w fun q => test _ (off B q)
  exact ⟨_,off A p,fun e => congrFun h e⟩

end RelativeCut

end
end PolygonDissection.Research.RowGraph
end

section
-- Source: PolygonDissection/Research/RowGraph/ThreeElements.lean
-- Modified for Lean 4.32.2 by the RegularJordan port; upstream 757b4a18, Apache-2.0.
-- import hoisted: import Mathlib.Data.Fintype.Card

/-! # Exhaustion on a three-element type -/
namespace PolygonDissection.Research.RowGraph
open Finset
open scoped Classical

variable {X : Type*} [Fintype X]

theorem three_exhaust (size : Fintype.card X = 3) {s t u : X}
    (st : s ≠ t) (su : s ≠ u) (tu : t ≠ u) (v : X) :
    v = s ∨ v = t ∨ v = u := by
  have h : ({s,t,u} : Finset X) = univ :=
    eq_univ_of_card _ (by simp [size,st,su,tu])
  simpa only [mem_insert,mem_singleton] using
    (show v ∈ ({s,t,u} : Finset X) by rw [h]; exact mem_univ _)

/-- Complete an ordered pair in a three-element set. -/
theorem third_of_three (size : Fintype.card X = 3) {s t : X} (n : s ≠ t) :
    ∃ u, s ≠ u ∧ t ≠ u ∧ ∀ v, v = s ∨ v = t ∨ v = u := by
  obtain ⟨u,_,h⟩ := exists_mem_notMem_of_card_lt_card
    (show ({s,t} : Finset X).card < univ.card by simp [n,size])
  simp only [mem_insert,mem_singleton,not_or] at h
  exact ⟨u,(Ne.symm h.1),(Ne.symm h.2),three_exhaust size n (Ne.symm h.1) (Ne.symm h.2)⟩

end PolygonDissection.Research.RowGraph
end

section
-- Source: PolygonDissection/Research/RowGraph/UnitSigns.lean
-- import hoisted: import Mathlib.Data.Nat.ModEq
-- import hoisted: import Mathlib.Data.Nat.Prime.Basic
-- import hoisted: import Mathlib.Tactic.Linarith
-- import hoisted: import Mathlib.Tactic.NormNum

/-! # The upper and lower halves of a reduced residue system

Two moduli can be compared through their gcd. Only representatives
of the classes of 1 and 3 in the common divisor will be needed.
-/
namespace PolygonDissection.Research.RowGraph
open scoped Classical
namespace UnitSigns
variable {m n a b d D p s : ℕ}

def Upper (n a : ℕ) := 2 * (a % n) < n

def Agree (m n : ℕ) := ∀ a b : ℕ, a.Coprime m → b.Coprime n →
  a ≡ b [MOD m.gcd n] → (Upper m a ↔ Upper n b)

theorem upper_of_lt (lt : 2*a < n) : Upper n a := by
  rwa [Upper,Nat.mod_eq_of_lt (show a < n by omega)]

theorem not_upper (lt : a < n) (le : n ≤ 2*a) : ¬Upper n a := by
  rw [Upper,Nat.mod_eq_of_lt lt]
  omega

theorem upper_one (h : 3 ≤ m) : Upper m 1 := upper_of_lt (by omega)

theorem upper_invariant (h : a ≡ b [MOD n]) : Upper n a ↔ Upper n b := by
  unfold Upper
  rw [show a % n = b % n from h]

theorem coprime_of_mod (h : a ≡ b [MOD n]) (hb : b.Coprime n) : a.Coprime n :=
  h.gcd_eq.trans hb

/-- Lift to an odd representative so that the fourth root of unity
is in the same cyclotomic field. -/
theorem odd_lift (h : a.Coprime n) :
    ∃ s, s.Coprime (4*n) ∧ s ≡ a [MOD n] := by
  have choose (x : ℕ) (odd : ¬ 2 ∣ x) (e : x ≡ a [MOD n]) :
      x.Coprime (4*n) ∧ x ≡ a [MOD n] := by
    have two := (Nat.prime_two.coprime_iff_not_dvd.mpr odd).symm
    exact ⟨(two.pow_right 2).mul_right (coprime_of_mod e h),e⟩
  by_cases even : 2 ∣ a
  · have odd : ¬2 ∣ n := fun t => by
      have u := Nat.dvd_gcd even t
      rw [show a.gcd n = 1 from h] at u
      omega
    exact ⟨a+n,choose _ (by omega) (by simp [Nat.ModEq])⟩
  exact ⟨a,choose _ even .rfl⟩

theorem witness (h : ¬ Agree m n) :
    ∃ s, s.Coprime (4*(m*n)) ∧ ¬(Upper m s ↔ Upper n s) := by
  unfold Agree at h
  push_neg at h
  obtain ⟨a,b,ha,hb,e,ne⟩ := h
  obtain ⟨k,hk,lk⟩ := Nat.chineseRemainder' e
  obtain ⟨s,u,t⟩ := odd_lift ((coprime_of_mod hk ha).mul_right (coprime_of_mod lk hb))
  have p := upper_invariant ((t.of_dvd (Nat.dvd_mul_right m n)).trans hk)
  have q := upper_invariant ((t.of_dvd (Nat.dvd_mul_left n m)).trans lk)
  exact ⟨s,u,fun g => by
    have t' := p.symm.trans (g.trans q)
    tauto⟩

theorem Agree.factor (h : Agree m n) (hm : 3 ≤ m) (hn : 3 ≤ n) :
    3 ≤ m.gcd n := by
  have neg : ¬Upper n (n-1) := not_upper (by omega) (by omega)
  have c : (n-1).Coprime n :=
    (Nat.coprime_self_sub_left (by omega : 1 ≤ n)).mpr (Nat.coprime_one_left _)
  have e : ¬ 1 ≡ n-1 [MOD m.gcd n] :=
    fun t => neg ((h 1 _ (Nat.coprime_one_left _) c t).mp (upper_one hm))
  have z := Nat.gcd_pos_of_pos_left n (by omega : 0 < m)
  have dvd := Nat.gcd_dvd_right m n
  by_contra! small
  apply e
  rw [Nat.modEq_iff_dvd' (by omega)]
  have hd : m.gcd n ∣ 2 := by
    rcases (by omega : m.gcd n = 1 ∨ m.gcd n = 2) with a|a <;> rw [a]
    decide
  rw [Nat.sub_sub]
  exact Nat.dvd_sub dvd hd

theorem reduced_not_zero (hn : 3 ≤ n) (h : s.Coprime n) :
    0 < s % n ∧ 2*(s%n) ≠ n := by
  have co : (s%n).Coprime n := coprime_of_mod (by simp [Nat.ModEq]) h
  constructor
  · by_contra! le
    rw [Nat.eq_zero_of_le_zero le] at co
    have := co.gcd_eq_one
    rw [Nat.gcd_zero_left] at this
    omega
  intro e
  have dvd : s % n ∣ n := ⟨2,by rw [mul_comm]; exact e.symm⟩
  have one := Nat.dvd_gcd (dvd_refl _) dvd
  rw [co.gcd_eq_one] at one
  have := Nat.eq_one_of_dvd_one one
  omega

end UnitSigns
end PolygonDissection.Research.RowGraph
end

section
-- Source: PolygonDissection/ScalarDescent.lean
-- Modified for Lean 4.32.2 by the RegularJordan port; upstream 757b4a18, Apache-2.0.
-- import hoisted: import Mathlib.LinearAlgebra.Basis.VectorSpace
-- import hoisted: import Mathlib.LinearAlgebra.Dual.Lemmas
-- import hoisted: import Mathlib.LinearAlgebra.Finsupp.LinearCombination
-- import hoisted: import Mathlib.Tactic.Push

/-!
# Scalar descent for finite linear systems

Draft against mathlib v4.19.0. Standalone until an actual Lean build succeeds.
The geometric reduction needs only the two witness forms below, not a
particular Gaussian elimination procedure or an explicit basis of a kernel.
-/

noncomputable section

open scoped BigOperators

namespace PolygonDissection.ScalarDescent

variable {K M : Type*} [Field K] [AddCommGroup M] [Module K M]

/-- A coordinate functional on an independent family extends to the ambient
space. No finiteness assumption on the ambient space or the family is needed. -/
theorem exists_coordinate_functional {T : Type*} [DecidableEq T] (w : T → M)
    (hw : LinearIndependent K w) (t : T) :
    ∃ p : M →ₗ[K] K, ∀ j, p (w j) = if j = t then 1 else 0 := by
  classical
  let f : (T →₀ K) →ₗ[K] M := Finsupp.linearCombination K w
  have hf : LinearMap.ker f = ⊥ := linearIndependent_iff_ker.mp hw
  obtain ⟨g, hg⟩ := f.exists_leftInverse_of_injective hf
  let p : M →ₗ[K] K := (Finsupp.lapply t).comp g
  refine ⟨p, ?_⟩
  intro j
  have hj : g (w j) = Finsupp.single j (1 : K) := by
    have h := LinearMap.congr_fun hg (Finsupp.single j (1 : K))
    simpa [f] using h
  change (g (w j)) t = _
  rw [hj, Finsupp.single_apply]

/-- One independent right-hand-side component can be specialized to 1,
with all other independent components specialized to 0. -/
theorem specialize_rhs {I J T : Type*} [Fintype I] [Fintype T]
    (A : J → I → K) (C : J → T → K) (w : T → M)
    (hw : LinearIndependent K w) (x : I → M)
    (hx : ∀ j, (∑ i, A j i • x i) = ∑ t, C j t • w t)
    (t : T) :
    ∃ y : I → K, ∀ j, (∑ i, A j i * y i) = C j t := by
  classical
  obtain ⟨p, hp⟩ := exists_coordinate_functional w hw t
  refine ⟨fun i => p (x i), ?_⟩
  intro j
  have h := congrArg (fun z => p z) (hx j)
  simpa [map_sum, map_smul, smul_eq_mul, hp, mul_ite] using h

/-- A nonzero scalar-linear combination in an ambient vector space has a
nonzero scalar coordinate. This descends a kernel witness to the base field. -/
theorem kernel_witness {I J : Type*} [Fintype I]
    (A : J → I → K) (b : I → K) (x : I → M)
    (hx : ∀ j, (∑ i, A j i • x i) = 0)
    (hn : (∑ i, b i • x i) ≠ 0) :
    ∃ y : I → K, (∀ j, (∑ i, A j i * y i) = 0) ∧
      (∑ i, b i * y i) ≠ 0 := by
  classical
  let B := Module.Basis.ofVectorSpace K M
  have hc : ∃ t, B.coord t (∑ i, b i • x i) ≠ 0 := by
    by_contra! h
    exact hn (B.forall_coord_eq_zero_iff.mp h)
  obtain ⟨t, ht⟩ := hc
  refine ⟨fun i => B.coord t (x i), ?_, ?_⟩
  · intro j
    have h := congrArg (fun z => B.coord t z) (hx j)
    simpa [map_sum, map_smul, smul_eq_mul] using h
  · simpa [map_sum, map_smul, smul_eq_mul] using ht

/-- Matrix-kernel non-inclusion: one failed row is enough to descend. -/
theorem kernel_noninclusion {I J L : Type*} [Fintype I]
    (A : J → I → K) (N : L → I → K) (x : I → M)
    (hx : ∀ j, (∑ i, A j i • x i) = 0)
    (hn : ∃ l, (∑ i, N l i • x i) ≠ 0) :
    ∃ y : I → K, (∀ j, (∑ i, A j i * y i) = 0) ∧
      ∃ l, (∑ i, N l i * y i) ≠ 0 := by
  obtain ⟨l, hl⟩ := hn
  obtain ⟨y, hy, hyl⟩ := kernel_witness A (N l) x hx hl
  exact ⟨y, hy, l, hyl⟩

end PolygonDissection.ScalarDescent
end
end

section
-- Source: PolygonDissection/AreaSuccessorPrune.lean
-- Modified for Lean 4.32.2 by the RegularJordan port; upstream 757b4a18, Apache-2.0.
-- import hoisted: import PolygonDissection.OrientedArea

/-! Replace the fine/coarse list construction in the all-forest
area argument by a pointwise identity on the existing raw face
permutation. This is an alternative adapter for the existing
area invariant. No bound on the number of flat points. -/
namespace PolygonDissection.AreaSuccessorPrune
open scoped BigOperators
open OrientedArea

section Additive
variable {H M : Type*} [Fintype H] [AddCommGroup M]
variable (next : Equiv.Perm H) (stop : H → Bool)

/-- An ordinary additive telescope. The same occurrence type
appears in every sum, so no fine/coarse lists or permutations of
projected endpoint pairs need be constructed. -/
theorem sum_prune (A G : H → M)
    (hloc : ∀ a, A a = G a -
      (if stop (next a) then 0 else G (next a))) :
    (∑ a, A a) = ∑ a, if stop a then G a else 0 := by
  classical
  let F : H → M := fun a => if stop a then 0 else G a
  let B : H → M := fun a => if stop a then G a else 0
  have hs : (∑ a, G a) = (∑ a, B a)+(∑ a, F a) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro a _
    cases h : stop a <;> simp [B,F,h]
  change (∑ a, A a) = ∑ a, B a
  calc
    _ = ∑ a, (G a-F (next a)) :=
      Finset.sum_congr rfl (fun a _ => hloc a)
    _ = (∑ a, G a)-(∑ a, F (next a)) := Finset.sum_sub_distrib _ _
    _ = (∑ a, G a)-(∑ a, F a) := by rw [Equiv.sum_comp next F]
    _ = _ := by rw [hs,add_sub_cancel_right]

end Additive

section Area
variable {H K : Type*} [Fintype H] [Field K]
variable (next : Equiv.Perm H) (stop : H → Bool)
variable (p finish : H → Point K)

/-- The actual first-stop finish is supplied by the existing Run
first-return lemmas. Collinearity is needed AFTER scalar descent:
the original real collinearity alone is not enough. -/
theorem wedge_prune
    (hstop : ∀ a, stop (next a)=true → finish a=p (next a))
    (hflat : ∀ a, stop (next a)=false → finish a=finish (next a))
    (hcol : ∀ a, stop (next a)=false →
      wedge (delta (p (next a)) (p a)) (delta (finish a) (p a))=0) :
    (∑ a, wedge (p a) (p (next a))) =
      ∑ a, if stop a then wedge (p a) (finish a) else 0 := by
  apply sum_prune next stop
  intro a
  cases h : stop (next a)
  · have he := insert_difference (p a) (p (next a)) (finish a)
    rw [hcol a h] at he
    have hsum := sub_eq_zero.mp he
    simp only [h,Bool.false_eq_true,if_false]
    rw [← hflat a h]
    exact eq_sub_of_add_eq hsum
  · simp [h,hstop a h]

end Area
end PolygonDissection.AreaSuccessorPrune
end

section
-- Source: PolygonDissection/CellAngleAccounting.lean
-- import hoisted: import PolygonDissection.DirectedAngle
-- import hoisted: import Mathlib.Data.Fintype.BigOperators
-- import hoisted: import Mathlib.Data.Finset.Card

/-! Local VD demand, before transferring from raw occurrences to the
existing owner-tagged true corners. Flat sectors have zero shifted
weight, so the angle balance does not require a separate flat count.
This is not a second component-balance or VD-graph definition.
Draft pending build. -/
namespace PolygonDissection.CellAngleAccounting
open scoped BigOperators
noncomputable section

def shifted (a : ℝ) : ℝ := a / (Real.pi/6) - 6

theorem shifted_flat : shifted Real.pi=0 := by
  unfold shifted
  field_simp [Real.pi_ne_zero]
  <;> ring

variable {H : Type*} [Fintype H]

/-- Local real angular sum, with the exterior and the true-piece
corners selected as disjoint subfinsets. Every other sector is flat.
The omitted flat sectors need not be counted. -/
theorem shifted_budget (a : H → ℝ) (K X : Finset H)
    (hdis : Disjoint K X)
    (hflat : ∀ d, d∉K → d∉X → a d=Real.pi)
    (hsum : ∑ d, a d=2*Real.pi) :
    (∑ d ∈ K, shifted (a d)) =
      12-6*(Fintype.card H : ℝ)-(∑ d ∈ X, shifted (a d)) := by
  classical
  have hp (d : H) : shifted (a d) =
      (if d∈K then shifted (a d) else 0) +
      (if d∈X then shifted (a d) else 0) := by
    by_cases hk : d∈K
    · have hx : d∉X := fun hx => Finset.disjoint_left.mp hdis hk hx
      simp [hk,hx]
    · by_cases hx : d∈X
      · simp [hk,hx]
      · simp [hk,hx,hflat d hk hx,shifted_flat]
  have he : (∑ d, shifted (a d)) =
      (∑ d∈K, shifted (a d))+(∑ d∈X, shifted (a d)) := by
    calc
      _ = ∑ d : H, ((if d∈K then shifted (a d) else 0) +
          (if d∈X then shifted (a d) else 0)) :=
        Finset.sum_congr rfl (fun d _ => hp d)
      _ = _ := by
        rw [Finset.sum_add_distrib]
        have hK : Finset.univ.filter (fun d : H => d∈K)=K := by ext; simp
        have hX : Finset.univ.filter (fun d : H => d∈X)=X := by ext; simp
        rw [← Finset.sum_filter,← Finset.sum_filter,hK,hX]
  have htot : (∑ d, shifted (a d))=12-6*(Fintype.card H : ℝ) := by
    unfold shifted
    rw [Finset.sum_sub_distrib]
    simp_rw [div_eq_mul_inv]
    rw [← Finset.sum_mul,hsum]
    have h12 : 2*Real.pi/(Real.pi/6)=12 := by
      field_simp [Real.pi_ne_zero]
      <;> ring
    rw [← div_eq_mul_inv]
    have heq : 2*Real.pi/(Real.pi*6⁻¹)=12 := by
      rw [← div_eq_mul_inv Real.pi 6]
      exact h12
    rw [heq]
    simp [mul_comm]
  rw [htot] at he
  linarith

/-- Interior vertices: the whole contribution is integral even before
the individual corner angles have been proved integral. -/
theorem interior_budget (a : H → ℝ) (K : Finset H)
    (hflat : ∀ d, d∉K → a d=Real.pi)
    (hsum : ∑ d, a d=2*Real.pi) :
    (∑ d∈K, shifted (a d))=12-6*(Fintype.card H : ℝ) := by
  simpa using shifted_budget a K ∅ (by simp) (fun d hd _ => hflat d hd) hsum

/-- Exterior vertices: subtract just the exterior sector. The
remaining demand depends on the raw degree and the actual target
angle, not the number of suppressed flat piece sectors. -/
theorem exterior_budget (a : H → ℝ) (K : Finset H) (e : H)
    (he : e∉K) (g : ℝ)
    (hext : a e=2*Real.pi-g)
    (hflat : ∀ d, d∉K → d≠e → a d=Real.pi)
    (hsum : ∑ d, a d=2*Real.pi) :
    (∑ d∈K, shifted (a d))=g/(Real.pi/6)-6*((Fintype.card H : ℝ)-1) := by
  classical
  have hd : Disjoint K ({e} : Finset H) := by
    rw [Finset.disjoint_left]
    intro d hd hm
    have h := Finset.mem_singleton.mp hm
    exact he (h ▸ hd)
  have h := shifted_budget a K {e} hd
    (fun d hk hx => hflat d hk (fun h => hx (Finset.mem_singleton.mpr h))) hsum
  simp only [Finset.sum_singleton,hext] at h
  unfold shifted at h ⊢
  have h12 : 2*Real.pi/(Real.pi/6)=12 := by
    field_simp [Real.pi_ne_zero]
    <;> ring
  rw [sub_div,h12] at h
  linarith


/-- The intrinsic straightness bridge needs only this numerical
equivalence. The existing leaf-side locallyStraight definition and
two-cell neighborhood provide the geometric converse. -/
theorem turn_pi_iff_opposite (u v : ℂ) (hu : u≠0) (hv : v≠0) :
    DirectedAngle.turn u v=Real.pi ↔
      ∃ k : ℝ, 0<k ∧ v=(k:ℂ)*(-u) := by
  constructor
  · intro h
    have hc := DirectedAngle.turn_coe u v
    rw [h] at hc
    have hphase : (Complex.arg v : Real.Angle)=(Complex.arg (-u) : Real.Angle) := by
      rw [Complex.arg_neg_coe_angle hu]
      exact (sub_eq_iff_eq_add.mp hc.symm).trans (add_comm _ _)
    have ha := congrArg Real.Angle.toReal hphase
    rw [(Real.Angle.toReal_coe_eq_self_iff_mem_Ioc.mpr (Complex.arg_mem_Ioc v)),
      (Real.Angle.toReal_coe_eq_self_iff_mem_Ioc.mpr (Complex.arg_mem_Ioc (-u)))] at ha
    have hs := (Complex.arg_eq_arg_iff (neg_ne_zero.mpr hu) hv).mp ha.symm
    exact ⟨‖v‖/‖-u‖,div_pos (norm_pos_iff.mpr hv)
      (norm_pos_iff.mpr (neg_ne_zero.mpr hu)),by simpa only [Complex.ofReal_div] using hs.symm⟩
  · rintro ⟨k,hk,rfl⟩
    have h := DirectedAngle.turn_positive_scale u (-u) 1 k zero_lt_one hk
    simpa only [Complex.ofReal_one,one_mul,DirectedAngle.turn_opposite u hu] using h

/-- For distinct rays, exchanging their order takes the complementary
positive turn. This includes the exterior angle at a target corner. -/
theorem turn_complement (u v : ℂ) (hne : Complex.arg u≠Complex.arg v) :
    DirectedAngle.turn u v+DirectedAngle.turn v u=2*Real.pi := by
  unfold DirectedAngle.turn
  rcases lt_or_gt_of_ne hne with h|h <;> split_ifs <;> linarith

/-- The actual target angles can be checked by dot/determinant values,
without calculating the argument of each ray separately. -/
theorem turn_of_trig (u v : ℂ) (a : ℝ) (ha : 0≤a ∧ a<2*Real.pi)
    (hc : Real.cos (DirectedAngle.turn u v)=Real.cos a)
    (hs : Real.sin (DirectedAngle.turn u v)=Real.sin a) :
    DirectedAngle.turn u v=a :=
  DirectedAngle.eq_of_phase (DirectedAngle.turn_range u v) ha (Real.Angle.cos_sin_inj hc hs)


/-- An actual exterior sector of k grid units supplies integer
demand directly. This avoids an intermediate interior-angle parameter
and does not count omitted flat sectors. -/
theorem exterior_grid_budget (a : H → ℝ) (K : Finset H) (e : H)
    (he : e∉K) (k : ℤ)
    (hext : a e=(k:ℝ)*(Real.pi/6))
    (hflat : ∀ d, d∉K → d≠e → a d=Real.pi)
    (hsum : ∑ d, a d=2*Real.pi) :
    (∑ d∈K, shifted (a d))=
      ((18-6*(Fintype.card H : ℤ)-k : ℤ):ℝ) := by
  classical
  have hd : Disjoint K ({e} : Finset H) := by
    rw [Finset.disjoint_left]
    intro d hd hm
    have h := Finset.mem_singleton.mp hm
    exact he (h ▸ hd)
  have h := shifted_budget a K {e} hd
    (fun d hk hx => hflat d hk (fun h => hx (Finset.mem_singleton.mpr h))) hsum
  have he' : shifted (a e)=(k:ℝ)-6 := by
    unfold shifted
    rw [hext,mul_div_cancel_right₀ _ (show Real.pi/6≠0 by positivity)]
  rw [Finset.sum_singleton,he'] at h
  push_cast
  linarith

end
end PolygonDissection.CellAngleAccounting
end

section
-- Source: PolygonDissection/ExactEdgeSubdivision.lean
-- import hoisted: import PolygonDissection.GeometricSubdivision

open Set
namespace PolygonDissection.ExactEdgeSubdivision
open GeometricSubdivision
noncomputable section

/-- Exact finite preimage on the closed parameter interval, including the
reverse implication needed to prevent artificial geometric vertices. -/
theorem exact_parameters {E : Type*} [DecidableEq E] (V : Finset E)
    (e : ℝ → E) (p : E → ℝ) (hp : Function.LeftInverse p e) :
    ∃ s : Finset ℝ, ∀ t, t ∈ s ↔ 0 ≤ t ∧ t ≤ 1 ∧ e t ∈ V := by
  classical
  let s := (V.filter (fun z => e (p z) = z ∧ 0 ≤ p z ∧ p z ≤ 1)).image p
  refine ⟨s,?_⟩
  intro t
  constructor
  · intro ht
    obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp ht
    obtain ⟨hzV,he,h0,h1⟩ := Finset.mem_filter.mp hz
    exact ⟨h0,h1,he.symm ▸ hzV⟩
  · rintro ⟨h0,h1,ht⟩
    apply Finset.mem_image.mpr
    refine ⟨e t,Finset.mem_filter.mpr ⟨ht,?_,?_,?_⟩,hp t⟩
    · exact congrArg e (hp t)
    · simpa only [hp t] using h0
    · simpa only [hp t] using h1

theorem plane_exact_parameters (V : Finset (ℝ × ℝ)) (a b : ℝ × ℝ) (hab : a ≠ b) :
    ∃ s : Finset ℝ, ∀ t, t ∈ s ↔ 0 ≤ t ∧ t ≤ 1 ∧ edgePoint a b t ∈ V := by
  classical
  by_cases h : a.1 = b.1
  · have h2 : a.2 ≠ b.2 := fun h2 => hab (Prod.ext h h2)
    exact exact_parameters V (edgePoint a b) (fun p => (p.2-a.2)/(b.2-a.2))
      (fun t => affine_parameter a.2 b.2 t h2)
  · exact exact_parameters V (edgePoint a b) (fun p => (p.1-a.1)/(b.1-a.1))
      (fun t => affine_parameter a.1 b.1 t h)

/-- Every point of the entire closed interval belongs to a consecutive cell,
including the final endpoint. -/
theorem closed_cell_cover (s : Finset ℝ) (h0 : 0 ∈ s) (h1 : 1 ∈ s)
    (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    ∃ u ∈ s, ∃ v ∈ s, u ≤ t ∧ t ≤ v ∧ u < v ∧
      ∀ w ∈ s, ¬ (u < w ∧ w < v) := by
  classical
  by_cases h : t < 1
  · obtain ⟨u,hu,v,hv,hut,htv,huv,hc⟩ := exists_consecutive_cell s h0 h1 t ht0 h
    exact ⟨u,hu,v,hv,hut,htv.le,huv,hc⟩
  have ht : t = 1 := le_antisymm ht1 (le_of_not_gt h)
  subst t
  let lower := s.filter (fun x => x < 1)
  have hn : lower.Nonempty := ⟨0,Finset.mem_filter.mpr ⟨h0,zero_lt_one⟩⟩
  let u := lower.max' hn
  have hu := Finset.mem_filter.mp (Finset.max'_mem lower hn)
  refine ⟨u,hu.1,1,h1,hu.2.le,le_refl 1,hu.2,?_⟩
  intro w hw hbetween
  exact (not_lt_of_ge (Finset.le_max' lower w (Finset.mem_filter.mpr ⟨hw,hbetween.2⟩))) hbetween.1

/-- This supplies exact endpoints and cells directly from finite geometric
vertices. The input contains neither a sorted list nor a subdivision certificate. -/
theorem plane_subdivision (V : Finset (ℝ × ℝ)) (a b : ℝ × ℝ) (hab : a ≠ b)
    (ha : a ∈ V) (hb : b ∈ V) :
    ∃ s : Finset ℝ, (∀ t, t ∈ s ↔ 0 ≤ t ∧ t ≤ 1 ∧ edgePoint a b t ∈ V) ∧
      ∀ t, 0 ≤ t → t ≤ 1 → ∃ u ∈ s, ∃ v ∈ s,
        u ≤ t ∧ t ≤ v ∧ u < v ∧ (∀ w ∈ s, ¬ (u < w ∧ w < v)) := by
  obtain ⟨s,hs⟩ := plane_exact_parameters V a b hab
  have h0 : 0 ∈ s := (hs 0).mpr ⟨le_refl 0,zero_le_one,by simpa [edgePoint] using ha⟩
  have h1 : 1 ∈ s := (hs 1).mpr ⟨zero_le_one,le_refl 1,by simpa [edgePoint] using hb⟩
  exact ⟨s,hs,fun t ht0 ht1 => closed_cell_cover s h0 h1 t ht0 ht1⟩

/-- The cells have geometric endpoints and no specified vertex in their open
interior. This is the exact interface used for common boundary refinement. -/
theorem plane_subdivision_no_interior_vertex (V : Finset (ℝ × ℝ)) (a b : ℝ × ℝ)
    (hab : a ≠ b) (ha : a ∈ V) (hb : b ∈ V) :
    ∃ s : Finset ℝ, (∀ t, t ∈ s ↔ 0 ≤ t ∧ t ≤ 1 ∧ edgePoint a b t ∈ V) ∧
      ∀ t, 0 ≤ t → t ≤ 1 → ∃ u ∈ s, ∃ v ∈ s,
        u ≤ t ∧ t ≤ v ∧ u < v ∧
          ∀ w, u < w → w < v → edgePoint a b w ∉ V := by
  obtain ⟨s,hs,hcells⟩ := plane_subdivision V a b hab ha hb
  refine ⟨s,hs,?_⟩
  intro t ht0 ht1
  obtain ⟨u,hu,v,hv,hut,htv,huv,hgap⟩ := hcells t ht0 ht1
  refine ⟨u,hu,v,hv,hut,htv,huv,?_⟩
  intro w huw hwv hwV
  have hu0 := ((hs u).mp hu).1
  have hv1 := ((hs v).mp hv).2.1
  exact hgap w ((hs w).mpr ⟨le_of_lt (lt_of_le_of_lt hu0 huw),
    le_of_lt (lt_of_lt_of_le hwv hv1),hwV⟩) ⟨huw,hwv⟩

end
end PolygonDissection.ExactEdgeSubdivision

#print axioms PolygonDissection.ExactEdgeSubdivision.exact_parameters

#print axioms PolygonDissection.ExactEdgeSubdivision.plane_exact_parameters

#print axioms PolygonDissection.ExactEdgeSubdivision.closed_cell_cover

#print axioms PolygonDissection.ExactEdgeSubdivision.plane_subdivision

#print axioms PolygonDissection.ExactEdgeSubdivision.plane_subdivision_no_interior_vertex
end

section
-- Source: PolygonDissection/IntegralAngleFlow.lean
-- import hoisted: import PolygonDissection.ReducedIncidence
-- import hoisted: import Mathlib.Tactic.NormNum
-- import hoisted: import Mathlib.Data.Real.Basic

/-! The existing AngleFlowBridge integer-flow results, extracted
verbatim to avoid importing finite classification and Foundations.
Names and proof bodies are unchanged. Unbuilt integration candidate. -/
noncomputable section
open scoped BigOperators

namespace PolygonDissection.AngleFlowBridge
open ReducedIncidence

variable {V E : Type*} [Fintype V] [Fintype E]
  [DecidableEq V] [DecidableEq E]

/-- Casting an integer edge flow commutes with reduced incidence. -/
theorem boundary_int_cast (r : V) (u v : E → V) (z : E → ℤ)
    (a : {b : V // b ≠ r}) :
    boundary (K := ℝ) r u v (fun e => (z e : ℝ)) a =
      (boundary (K := ℤ) r u v z a : ℝ) := by
  rw [boundary_apply,boundary_apply]
  push_cast
  apply Finset.sum_congr rfl
  intro e _
  by_cases hu : u e = a.val <;> by_cases hv : v e = a.val <;> simp [hu,hv]

/-- Every integral reduced vertex demand on a connected graph has an
integral edge solution, even if the given solution was over the reals. -/
theorem integral_lift (r : V) (u v : E → V)
    (hconn : ∀ a, Relation.ReflTransGen (Adj u v) r a)
    (b : {a : V // a ≠ r} → ℤ) (x : E → ℝ)
    (hx : ∀ a, boundary r u v x a = (b a : ℝ)) :
    ∃ z : E → ℤ, boundary (K := ℝ) r u v
      (fun e => x e - (z e : ℝ)) = 0 := by
  obtain ⟨z,hz⟩ := surjective_boundary (K := ℤ) r u v hconn b
  refine ⟨z,?_⟩
  have he : (fun e => x e - (z e : ℝ)) =
      x - (fun e => (z e : ℝ)) := rfl
  rw [he, map_sub]
  funext a
  simp only [Pi.sub_apply, Pi.zero_apply]
  rw [hx, boundary_int_cast, hz, sub_self]

/-- In a connected component of cycle rank zero the real solution is
the integer solution. No bridge cut or simple path is needed. -/
theorem forest_integral (r : V) (u v : E → V)
    (hconn : ∀ a, Relation.ReflTransGen (Adj u v) r a)
    (htree : Fintype.card E + 1 = Fintype.card V)
    (b : {a : V // a ≠ r} → ℤ) (x : E → ℝ)
    (hx : ∀ a, boundary r u v x a = (b a : ℝ)) :
    ∃ z : E → ℤ, ∀ e, x e = (z e : ℝ) := by
  obtain ⟨z,hz⟩ := integral_lift r u v hconn b x hx
  have hd := kernel_dimension (K := ℝ) r u v hconn
  have hc := root_card r
  have h0 : Module.finrank ℝ (LinearMap.ker (boundary (K := ℝ) r u v)) = 0 := by
    omega
  have hk : (LinearMap.ker (boundary (K := ℝ) r u v)) = ⊥ :=
    Submodule.finrank_eq_zero.mp h0
  have hm : (fun e => x e - (z e : ℝ)) ∈
      (LinearMap.ker (boundary (K := ℝ) r u v)) := LinearMap.mem_ker.mpr hz
  rw [hk, Submodule.mem_bot] at hm
  refine ⟨z,fun e => ?_⟩
  exact sub_eq_zero.mp (congrFun hm e)

end PolygonDissection.AngleFlowBridge
end
end

section
-- Source: PolygonDissection/LeafCountCore.lean
-- import hoisted: import PolygonDissection.LeafPairTransport
-- import hoisted: import Mathlib.SetTheory.Cardinal.Finite
-- import hoisted: import Mathlib.Data.Fintype.Prod
-- import hoisted: import Mathlib.Data.Fintype.Sum
-- import hoisted: import Mathlib.Data.Fintype.EquivFin

/-!
The only graph estimate used here is an explicit parameter,
instantiated by ReducedIncidence.connected_edge_lower_bound in LeafComponentCount. Representatives are selected once by an
injective natural key; the two involutions have disjoint edge tags.
-/
namespace PolygonDissection.LeafCountCore
open LeafPairTransport
noncomputable section

universe u

/-- The interface of the existing connected-edge lower bound, isolated
so the finite cardinal arithmetic can be checked without linear algebra. -/
abbrev Adj {V E : Type u} (u v : E → V) (a b : V) : Prop :=
  ∃ e, (u e = a ∧ v e = b) ∨ (u e = b ∧ v e = a)

def EdgeLowerBound : Prop :=
  ∀ (V E : Type u) [Fintype V] [Fintype E]
    (r : V) (u v : E → V),
    (∀ a, Relation.ReflTransGen (Adj u v) r a) →
    Fintype.card V ≤ Fintype.card E + 1

abbrev Rep {X : Type*} (key : X → ℕ) (f : X → X) :=
  {x : X // key x < key (f x)}

abbrev Moved {X : Type*} (f : X → X) := {x : X // f x ≠ x}

/-- One representative and one bit enumerate exactly the moved points. -/
def repEquiv {X : Type*} (key : X → ℕ) (hk : Function.Injective key)
    (f : X → X) (hf : Function.Involutive f) :
    Rep key f × Bool ≃ Moved f where
  toFun d := if d.2 then
      ⟨f d.1.val,fun h => (ne_of_lt d.1.property) (congrArg key ((hf d.1.val).symm.trans h))⟩
    else
      ⟨d.1.val,fun h => (ne_of_lt d.1.property) (congrArg key h.symm)⟩
  invFun x := if h : key x.val < key (f x.val) then
      (⟨x.val,h⟩,false)
    else
      (⟨f x.val,by
        rw [hf]
        exact lt_of_le_of_ne (le_of_not_gt h) (fun e => x.property (hk e))⟩,true)
  left_inv := by
    rintro ⟨⟨x,hx⟩,b⟩
    cases b
    · simp [hx]
    · have hn : ¬ key (f x) < key x := not_lt_of_ge hx.le
      simp [hf x,hn]
  right_inv := by
    intro x
    by_cases h : key x.val < key (f x.val)
    · simp [h]
    · simp [h,hf x.val]

theorem card_moved {X : Type*} [Finite X]
    (key : X → ℕ) (hk : Function.Injective key)
    (f : X → X) (hf : Function.Involutive f) :
    Nat.card (Moved f) = 2 * Nat.card (Rep key f) := by
  classical
  letI : Fintype (Rep key f) := Fintype.ofFinite _
  letI : Fintype (Moved f) := Fintype.ofFinite _
  have h := Fintype.card_congr (repEquiv key hk f hf)
  rw [Fintype.card_prod,Fintype.card_bool] at h
  simp only [Nat.card_eq_fintype_card]
  omega

/-- In a connected finite two-involution system the number of fixed
points of I is even and at most two. In particular if there is a leaf
then there are exactly two. -/
theorem connected_leaf_count {X : Type u} [Fintype X]
    (bound : EdgeLowerBound.{u})
    (C I : X → X) (hC : Function.Involutive C) (hI : Function.Involutive I)
    (hfree : ∀ x, C x ≠ x) (a : Leaf I)
    (hconn : ∀ x, Reach C I a.val x) :
    Nat.card (Leaf I) = 2 := by
  classical
  let key : X → ℕ := fun x => (Fintype.equivFin X x).val
  have hk : Function.Injective key := fun x y h =>
    (Fintype.equivFin X).injective (Fin.ext h)
  let E := Rep key C ⊕ Rep key I
  let u : E → X := Sum.elim Subtype.val Subtype.val
  let v : E → X := Sum.elim (fun x => C x.val) (fun x => I x.val)
  letI : Fintype (Rep key C) := Fintype.ofFinite _
  letI : Fintype (Rep key I) := Fintype.ofFinite _
  letI : Fintype (Moved C) := Fintype.ofFinite _
  letI : Fintype (Moved I) := Fintype.ofFinite _
  letI : Fintype (Leaf I) := Fintype.ofFinite _
  letI : Fintype E := Fintype.ofFinite _
  have hCcount := card_moved key hk C hC
  have hIcount := card_moved key hk I hI
  let efull : Moved C ≃ X :=
    { toFun := Subtype.val
      invFun := fun x => ⟨x,hfree x⟩
      left_inv := fun x => Subtype.ext rfl
      right_inv := fun _ => rfl }
  have hfull : Nat.card (Moved C) = Nat.card X := Nat.card_congr efull
  let esplit : Leaf I ⊕ Moved I ≃ X :=
    { toFun := Sum.elim Subtype.val Subtype.val
      invFun := fun x => if h : I x = x then Sum.inl ⟨x,h⟩ else Sum.inr ⟨x,h⟩
      left_inv := by
        rintro (x | x)
        · simp [x.property]
        · simp [x.property]
      right_inv := by
        intro x
        by_cases h : I x = x <;> simp [h] }
  have hsplit := Nat.card_congr esplit
  rw [Nat.card_sum] at hsplit
  have hE : Nat.card E = Nat.card (Rep key C) + Nat.card (Rep key I) := by
    rw [Nat.card_sum]
  have hcstep (x : X) : Adj u v x (C x) := by
    by_cases h : key x < key (C x)
    · exact ⟨Sum.inl ⟨x,h⟩,Or.inl ⟨rfl,rfl⟩⟩
    · have h' : key (C x) < key x :=
        lt_of_le_of_ne (le_of_not_gt h) (fun he => hfree x (hk he))
      have hr : key (C x) < key (C (C x)) := by rwa [hC]
      exact ⟨Sum.inl ⟨C x,hr⟩,Or.inr ⟨rfl,hC x⟩⟩
  have histep (x : X) : Relation.ReflTransGen (Adj u v) x (I x) := by
    by_cases he : I x = x
    · rw [he]
    by_cases h : key x < key (I x)
    · exact Relation.ReflTransGen.single ⟨Sum.inr ⟨x,h⟩,Or.inl ⟨rfl,rfl⟩⟩
    · have h' : key (I x) < key x :=
        lt_of_le_of_ne (le_of_not_gt h) (fun hh => he (hk hh))
      have hr : key (I x) < key (I (I x)) := by rwa [hI]
      exact Relation.ReflTransGen.single ⟨Sum.inr ⟨I x,hr⟩,Or.inr ⟨rfl,hI x⟩⟩
  have hg (x : X) : Relation.ReflTransGen (Adj u v) a.val x := by
    have h := hconn x
    induction h with
    | refl => exact Relation.ReflTransGen.refl
    | @tail b c _ hbc ih =>
      rcases hbc with he | he
      · rw [he]
        exact ih.tail (hcstep b)
      · rw [he]
        exact ih.trans (histep b)
  have hlower := bound X E a.val u v hg
  have hpos : 0 < Fintype.card (Leaf I) := Fintype.card_pos_iff.mpr ⟨a⟩
  simp only [Nat.card_eq_fintype_card] at hCcount hIcount hfull hE hsplit ⊢
  omega

/-- Restrict the two involutions to a reachable component and identify
its fixed points with the original reachable leaves. -/
theorem component_leaf_count {X : Type u} [Fintype X]
    (bound : EdgeLowerBound.{u})
    (C I : X → X) (hC : Function.Involutive C) (hI : Function.Involutive I)
    (hfree : ∀ x, C x ≠ x) [Fintype (Leaf I)] (a : Leaf I) :
    (componentLeaves C I a).card = 2 := by
  classical
  let K := {x : X // Reach C I a.val x}
  let c : K → K := fun x => ⟨C x.val,x.property.tail (Or.inl rfl)⟩
  let i : K → K := fun x => ⟨I x.val,x.property.tail (Or.inr rfl)⟩
  have hc : Function.Involutive c := fun x => Subtype.ext (hC x.val)
  have hi : Function.Involutive i := fun x => Subtype.ext (hI x.val)
  have hf : ∀ x, c x ≠ x := fun x h => hfree x.val (congrArg Subtype.val h)
  let root : K := ⟨a.val,Relation.ReflTransGen.refl⟩
  let leaf : Leaf i := ⟨root,Subtype.ext a.property⟩
  have hconn (x : K) : Reach c i root x := by
    have h : ∃ y : K, y.val = x.val ∧ Reach c i root y :=
      lift_reach C I c i Subtype.val (fun _ => rfl) (fun _ => rfl) root x.property
    obtain ⟨y,hy,hr⟩ := h
    have he : y = x := Subtype.ext hy
    rwa [he] at hr
  letI : Fintype K := Fintype.ofFinite _
  have hcount := connected_leaf_count bound c i hc hi hf leaf hconn
  let S := componentLeaves C I a
  let e : Leaf i ≃ ↥S :=
    { toFun := fun x => ⟨⟨x.val.val,congrArg Subtype.val x.property⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _,x.val.property⟩⟩
      invFun := fun x => ⟨⟨x.val.val,(Finset.mem_filter.mp x.property).2⟩,
        Subtype.ext x.val.property⟩
      left_inv := fun x => Subtype.ext (Subtype.ext rfl)
      right_inv := fun x => Subtype.ext (Subtype.ext rfl) }
  letI : Fintype (Leaf i) := Fintype.ofFinite _
  have he := Nat.card_congr e
  rw [hcount,Nat.card_eq_fintype_card,Fintype.card_coe] at he
  exact he.symm

theorem uniqueOther_of_involutions {X : Type u} [Fintype X]
    (bound : EdgeLowerBound.{u})
    (C I : X → X) (hC : Function.Involutive C) (hI : Function.Involutive I)
    (hfree : ∀ x, C x ≠ x) :
    UniqueOther C I := by
  classical
  letI : Fintype (Leaf I) := Fintype.ofFinite _
  exact uniqueOther_of_card_two C I (component_leaf_count bound C I hC hI hfree)

end
end PolygonDissection.LeafCountCore
end

section
-- Source: PolygonDissection/LeafRibbonColors.lean
-- import hoisted: import PolygonDissection.LeafPairTransport

/-! Extend boundary-circuit labels across a true edge path.  Closed
paths need no additional labels. Complete the exact-overlap involution
with the local turns on its fixed slots only. -/
namespace PolygonDissection.LeafRibbonColors
open LeafPairTransport
noncomputable section
variable {D B : Type*} (C I : D → D)
variable (hc : Function.Involutive C) (hi : Function.Involutive I)
variable (two : UniqueOther C I) (color : Leaf I → B) (defaultColor : B)
variable (mate : ∀ p, color (partner C I two p) = color p)

include mate in
private theorem agree (a b : Leaf I) (h : Reach C I a.val b.val) : color a = color b := by
  by_cases same : b = a
  · rw [same]
  · rw [← partner_eq C I two a b same h, mate]

def paint (d : D) : B := by
  classical
  exact if h : ∃ a : Leaf I, Reach C I d a.val then color h.choose else defaultColor

include hc hi mate in
theorem at_leaf_of_reach (d : D) (a : Leaf I) (hr : Reach C I d a.val) :
    paint C I color defaultColor d = color a := by
  classical
  let h : ∃ b : Leaf I, Reach C I d b.val := ⟨a,hr⟩
  rw [paint,dif_pos h]
  exact agree C I two color mate _ a ((reach_symmetric C I hc hi h.choose_spec).trans hr)

include hc hi mate in
theorem invariant {d g : D} (hg : Reach C I d g) :
    paint C I color defaultColor d = paint C I color defaultColor g := by
  classical
  by_cases h : ∃ a : Leaf I, Reach C I g a.val
  · obtain ⟨a,ha⟩ := h
    exact (at_leaf_of_reach C I hc hi two color defaultColor mate d a (hg.trans ha)).trans
      (at_leaf_of_reach C I hc hi two color defaultColor mate g a ha).symm
  · have no : ¬∃ a : Leaf I, Reach C I d a.val := by
      rintro ⟨a,ha⟩
      exact h ⟨a,(reach_symmetric C I hc hi hg).trans ha⟩
    simp [paint,no,h]

def complete (J : Leaf I → Leaf I) (d : D) : D := by
  classical
  exact if h : I d = d then (J ⟨d,h⟩).val else I d

theorem complete_leaf (J : Leaf I → Leaf I) (p : Leaf I) :
    complete I J p.val = (J p).val := by simp [complete,p.property]

include hi in
theorem complete_involutive (J : Leaf I → Leaf I) (hj : Function.Involutive J) :
    Function.Involutive (complete I J) := by
  classical
  intro d
  by_cases h : I d = d
  · let p : Leaf I := ⟨d,h⟩
    change complete I J (complete I J p.val) = p.val
    rw [complete_leaf,complete_leaf,hj]
  · have h' : I (I d) ≠ I d := fun eq => h ((hi d).symm.trans eq).symm
    simp only [complete,dif_neg h,dif_neg h',hi d,dif_neg (Ne.symm h)]

theorem complete_free (J : Leaf I → Leaf I) (hj : ∀ a, J a ≠ a) :
    ∀ d, complete I J d ≠ d := by
  classical
  intro d
  by_cases h : I d = d
  · exact fun eq => hj ⟨d,h⟩ (Subtype.ext ((complete_leaf I J ⟨d,h⟩).symm.trans eq))
  · simpa [complete,h] using h

include hc hi mate in
theorem paint_complete (J : Leaf I → Leaf I) (turn : ∀ a, color (J a) = color a)
    (d : D) : paint C I color defaultColor (complete I J d) = paint C I color defaultColor d := by
  classical
  by_cases h : I d = d
  · let p : Leaf I := ⟨d,h⟩
    change paint C I color defaultColor (complete I J p.val) = _
    rw [complete_leaf,at_leaf_of_reach C I hc hi two color defaultColor mate _ (J p) .refl,
      turn,at_leaf_of_reach C I hc hi two color defaultColor mate _ p .refl]
  · rw [complete,dif_neg h]
    exact (invariant C I hc hi two color defaultColor mate
      (.single (Or.inr (rfl : I d = I d)))).symm

end
end PolygonDissection.LeafRibbonColors
#print axioms PolygonDissection.LeafRibbonColors.paint_complete
end

section
-- Source: PolygonDissection/LeafSlotPairing.lean
-- import hoisted: import PolygonDissection.LeafPairTransport

/-!
# Leaf endpoints in the edge-indexed product convention

Use CornerSlots.edgeSlots to move between corner-indexed slots and
edge-indexed slots before applying this interface. No new graph or
finite-model numbering is introduced here.
-/
namespace PolygonDissection.LeafSlotPairing
open LeafPairTransport
noncomputable section

variable {X : Type*}
variable (C I : X → X) (Cs Is : X × Bool → X × Bool)

def flip (d : X × Bool) : X × Bool := (d.1,!d.2)

theorem flip_involutive : Function.Involutive (flip : X × Bool → X × Bool) := by
  rintro ⟨a,b⟩
  cases b <;> rfl

/-- Reflection of fixed status identifies slot leaves with base leaves
times Bool, without counting either type. -/
def leafSlots (hf : ∀ d, Is d = d ↔ I d.1 = d.1) :
    Leaf I × Bool ≃ Leaf Is where
  toFun d := ⟨(d.1.val,d.2),(hf _).mpr d.1.property⟩
  invFun d := (⟨d.val.1,(hf d.val).mp d.property⟩,d.val.2)
  left_inv := by
    rintro ⟨⟨a,ha⟩,b⟩
    rfl
  right_inv := by
    rintro ⟨⟨a,b⟩,h⟩
    rfl

def slotPartner (h : UniqueOther Cs Is)
    (hf : ∀ d, Is d = d ↔ I d.1 = d.1) :
    Leaf I × Bool → Leaf I × Bool :=
  fun d => (leafSlots I Is hf).symm
    (partner Cs Is h (leafSlots I Is hf d))

theorem slotPartner_involutive (h : UniqueOther Cs Is)
    (hf : ∀ d, Is d = d ↔ I d.1 = d.1)
    (hC : Function.Involutive Cs) (hI : Function.Involutive Is) :
    Function.Involutive (slotPartner I Cs Is h hf) := by
  intro d
  unfold slotPartner
  simp only [(leafSlots I Is hf).apply_symm_apply]
  simp only [partner_involutive Cs Is hC hI h ((leafSlots I Is hf) d),
    (leafSlots I Is hf).symm_apply_apply]

theorem slotPartner_base (h : UniqueOther C I) (hs : UniqueOther Cs Is)
    (hf : ∀ d, Is d = d ↔ I d.1 = d.1)
    (hC : ∀ d, (Cs d).1 = C d.1) (hI : ∀ d, (Is d).1 = I d.1)
    (d : Leaf I × Bool) :
    (slotPartner I Cs Is hs hf d).1 = partner C I h d.1 := by
  apply Subtype.ext
  exact partner_projection C I Cs Is h hs Prod.fst hC hI hf
    (leafSlots I Is hf d)

theorem slotPartner_flip (hs : UniqueOther Cs Is)
    (hf : ∀ d, Is d = d ↔ I d.1 = d.1)
    (hC : ∀ d, flip (Cs d) = Cs (flip d))
    (hI : ∀ d, flip (Is d) = Is (flip d))
    (a : Leaf I) (b : Bool) :
    (slotPartner I Cs Is hs hf (a,!b)).2 =
      !(slotPartner I Cs Is hs hf (a,b)).2 := by
  have he := partner_commutes Cs Is flip hs hC hI
    flip_involutive.injective (leafSlots I Is hf (a,b))
  have hb := congrArg Prod.snd he
  exact hb.symm

/-- The finite leaf pairing and reversal bit are read from the same
slot involution. All remaining geometric invariants can be transported
along the returned reachability, with no reconstruction of paths. -/
theorem pairing_data (h : UniqueOther C I) (hs : UniqueOther Cs Is)
    (hC : Function.Involutive C) (hI : Function.Involutive I)
    (hCs : Function.Involutive Cs) (hIs : Function.Involutive Is)
    (hf : ∀ d, Is d = d ↔ I d.1 = d.1)
    (hpC : ∀ d, (Cs d).1 = C d.1) (hpI : ∀ d, (Is d).1 = I d.1)
    (hvC : ∀ d, flip (Cs d) = Cs (flip d))
    (hvI : ∀ d, flip (Is d) = Is (flip d)) :
    ∃ p : Leaf I → Leaf I, ∃ rev : Leaf I → Bool,
      (∀ a, p a ≠ a) ∧ Function.Involutive p ∧
      (∀ a, rev (p a) = rev a) ∧
      (∀ a, Reach C I a.val (p a).val) ∧
      (∀ a b, Reach Cs Is (a.val,b)
        ((p a).val,Bool.xor b (rev a))) := by
  let p := partner C I h
  let M := slotPartner I Cs Is hs hf
  let rev (a : Leaf I) := (M (a,false)).2
  have hform (a : Leaf I) (b : Bool) :
      M (a,b) = (p a,Bool.xor b (rev a)) := by
    apply Prod.ext
    · exact slotPartner_base C I Cs Is h hs hf hpC hpI (a,b)
    · exact bit_map_xor (fun b => (M (a,b)).2)
        (slotPartner_flip I Cs Is hs hf hvC hvI a) b
  have hm := slotPartner_involutive I Cs Is hs hf hCs hIs
  refine ⟨p,rev,fun a => (partner_spec C I h a).1,
    partner_involutive C I hC hI h,paired_xor_symmetric p rev M hm hform,
    fun a => (partner_spec C I h a).2,?_⟩
  intro a b
  have hr := (partner_spec Cs Is hs (leafSlots I Is hf (a,b))).2
  have he : leafSlots I Is hf (M (a,b)) =
      partner Cs Is hs (leafSlots I Is hf (a,b)) :=
    (leafSlots I Is hf).apply_symm_apply _
  rw [← he,hform] at hr
  exact hr


/-- The standard edge-indexed lift of a map and a reversal bit. -/
def lift (f : X → X) (r : X → Bool) (d : X × Bool) : X × Bool :=
  (f d.1,Bool.xor d.2 (r d.1))

theorem lift_involutive (f : X → X) (r : X → Bool)
    (hf : Function.Involutive f) (hr : ∀ a, r (f a) = r a) :
    Function.Involutive (lift f r) := by
  rintro ⟨a,b⟩
  cases b <;> cases h : r a <;> simp [lift,hf a,hr a,h]

theorem lift_flip (f : X → X) (r : X → Bool) (d : X × Bool) :
    flip (lift f r d) = lift f r (flip d) := by
  rcases d with ⟨a,b⟩
  cases b <;> cases h : r a <;> simp [lift,flip,h]

/-- Complete overlap exchanges the two endpoints when nonfixed, and
leaves both endpoints fixed on an unmatched true edge. -/
noncomputable def exactReverse (f : X → X) (a : X) : Bool := by
  classical
  exact decide (f a ≠ a)

theorem exactReverse_invariant (f : X → X) (hf : Function.Involutive f)
    (a : X) : exactReverse f (f a) = exactReverse f a := by
  classical
  by_cases h : f a = a
  · rw [h]
  · have hn : f (f a) ≠ f a := by rw [hf]; exact Ne.symm h
    simp [exactReverse,h,hn]

theorem exactLift_fixed (f : X → X) (d : X × Bool) :
    lift f (exactReverse f) d = d ↔ f d.1 = d.1 := by
  constructor
  · intro h
    exact congrArg Prod.fst h
  · intro h
    rcases d with ⟨a,b⟩
    change f a = a at h
    classical
    cases b <;> simp [lift,exactReverse,h]

/-- Canonical edge lifts supply all projection, flip and fixedness
obligations of pairing_data. Geometry identifies the actual lifts
with these formulas; the leaf-count theorem supplies h and hs. -/
theorem pairing_data_canonical (revC : X → Bool)
    (h : UniqueOther C I)
    (hs : UniqueOther (lift C revC) (lift I (exactReverse I)))
    (hC : Function.Involutive C) (hI : Function.Involutive I)
    (hr : ∀ a, revC (C a) = revC a) :
    ∃ p : Leaf I → Leaf I, ∃ rev : Leaf I → Bool,
      (∀ a, p a ≠ a) ∧ Function.Involutive p ∧
      (∀ a, rev (p a) = rev a) ∧
      (∀ a, Reach C I a.val (p a).val) ∧
      (∀ a b, Reach (lift C revC) (lift I (exactReverse I)) (a.val,b)
        ((p a).val,Bool.xor b (rev a))) :=
  pairing_data C I (lift C revC) (lift I (exactReverse I)) h hs hC hI
    (lift_involutive C revC hC hr)
    (lift_involutive I (exactReverse I) hI (exactReverse_invariant I hI))
    (exactLift_fixed I) (fun _ => rfl) (fun _ => rfl)
    (lift_flip C revC) (lift_flip I (exactReverse I))

end
end PolygonDissection.LeafSlotPairing
end

section
-- Source: PolygonDissection/LeafVDComponentBase.lean
-- Modified for Lean 4.32.2 by the RegularJordan port; upstream 757b4a18, Apache-2.0.
-- import hoisted: import PolygonDissection.ReducedIncidence
-- import hoisted: import PolygonDissection.LeafPairTransport

/-! Restrict the finite actual angle graph to one component.
No numbering of components and no canonical choice of a root is needed.
The edge type keeps parallel occurrences distinct. -/
namespace PolygonDissection.LeafVDComponent
open ReducedIncidence LeafPairTransport
noncomputable section

variable {V E D : Type*}
variable (u v : E → V) (root : V)

abbrev Connected (x : V) := Relation.ReflTransGen (Adj u v) root x
abbrev CV := {x : V // Connected u v root x}
abbrev CE := {e : E // Connected u v root (u e)}

theorem adj_symm : Symmetric (Adj u v) := by
  rintro x y ⟨e,h|h⟩
  · exact ⟨e,Or.inr ⟨h.1,h.2⟩⟩
  · exact ⟨e,Or.inl ⟨h.1,h.2⟩⟩

/-- Transport the old explicit symmetry witness through the current typeclass API. -/
theorem adj_reach_symm {x y : V} (h : Relation.ReflTransGen (Adj u v) x y) :
    Relation.ReflTransGen (Adj u v) y x := by
  letI : Std.Symm (Adj u v) := ⟨fun _ _ e => adj_symm u v e⟩
  exact symm h

theorem edge_connected_iff (e : E) :
    Connected u v root (u e) ↔ Connected u v root (v e) := by
  exact ⟨fun h => h.tail ⟨e,Or.inl ⟨rfl,rfl⟩⟩,
    fun h => h.tail ⟨e,Or.inr ⟨rfl,rfl⟩⟩⟩

def src (e : CE u v root) : CV u v root := ⟨u e.val,e.property⟩
def dst (e : CE u v root) : CV u v root :=
  ⟨v e.val,(edge_connected_iff u v root e.val).mp e.property⟩
def base : CV u v root := ⟨root,Relation.ReflTransGen.refl⟩

theorem adj_restrict {x y : CV u v root} (h : Adj u v x.val y.val) :
    Adj (src u v root) (dst u v root) x y := by
  obtain ⟨e,he|he⟩ := h
  · have hu : Connected u v root (u e) := he.1.symm ▸ x.property
    exact ⟨⟨e,hu⟩,Or.inl ⟨Subtype.ext he.1,Subtype.ext he.2⟩⟩
  · have hu : Connected u v root (u e) := he.1.symm ▸ y.property
    exact ⟨⟨e,hu⟩,Or.inr ⟨Subtype.ext he.1,Subtype.ext he.2⟩⟩

theorem connected (x : CV u v root) :
    Relation.ReflTransGen (Adj (src u v root) (dst u v root)) (base u v root) x := by
  rcases x with ⟨x,hx⟩
  induction hx with
  | refl => exact Relation.ReflTransGen.refl
  | @tail b c hb hbc ih =>
    exact ih.tail (adj_restrict u v root (x := ⟨b,hb⟩) (y := ⟨c,hb.tail hbc⟩) hbc)

section Slots
variable (vertex : D → V) (edge : D → E) (C I : D → D)
variable (hCends : ∀ d,
  (vertex d = u (edge d) ∧ vertex (C d) = v (edge d)) ∨
  (vertex d = v (edge d) ∧ vertex (C d) = u (edge d)))
variable (hIvertex : ∀ d, vertex (I d) = vertex d)

include hCends in
theorem C_adj (d : D) : Adj u v (vertex d) (vertex (C d)) := by
  rcases hCends d with h|h
  · exact ⟨edge d,Or.inl ⟨h.1.symm,h.2.symm⟩⟩
  · exact ⟨edge d,Or.inr ⟨h.2.symm,h.1.symm⟩⟩

end Slots

def rank : ℕ :=
  Nat.card (CE u v root) + 1 - Nat.card (CV u v root)

theorem rank_zero_iff [Finite V] [Finite E]
    [Fintype (CV u v root)] [Fintype (CE u v root)] :
    rank u v root = 0 ↔
      Fintype.card (CE u v root) + 1 = Fintype.card (CV u v root) := by
  classical
  unfold rank
  rw [Nat.card_eq_fintype_card,Nat.card_eq_fintype_card]
  have h := connected_edge_lower_bound (K := ℚ) (base u v root)
    (src u v root) (dst u v root) (connected u v root)
  omega

/-- The component is independent of the chosen starting vertex. Use
equality of the two actual subtypes, not canonical graph numbering. -/
theorem connected_iff_of_reach {s : V}
    (h : Connected u v root s) (x : V) :
    Connected u v root x ↔ Connected u v s x :=
  ⟨fun hx => (adj_reach_symm u v h).trans hx,
    fun hx => h.trans hx⟩

theorem rank_invariant {s : V} (h : Connected u v root s) :
    rank u v root = rank u v s := by
  have hv : (fun x => Connected u v root x) =
      (fun x => Connected u v s x) :=
    funext (fun x => propext (connected_iff_of_reach u v root h x))
  have he : (fun e : E => Connected u v root (u e)) =
      (fun e : E => Connected u v s (u e)) :=
    funext (fun e => propext (connected_iff_of_reach u v root h (u e)))
  unfold rank CV CE
  rw [hv,he]

end
end PolygonDissection.LeafVDComponent
end

section
-- Source: PolygonDissection/LocalPolygonGeometry.lean
-- import hoisted: import PolygonDissection.GeometricSubdivision
-- import hoisted: import Mathlib.Analysis.Convex.Topology
-- import hoisted: import Mathlib.Topology.MetricSpace.Basic
-- import hoisted: import Mathlib.Topology.Connected.Basic

open Set

namespace PolygonDissection.LocalPolygonGeometry

/-- The affine closed segment, with both endpoints included. -/
def edgeSet (a b : ℝ × ℝ) : Set (ℝ × ℝ) :=
  GeometricSubdivision.edgePoint a b '' Icc 0 1

theorem edgeSet_isCompact (a b : ℝ × ℝ) : IsCompact (edgeSet a b) := by
  apply isCompact_Icc.image
  exact (continuous_const.add (continuous_id.mul continuous_const)).prodMk
    (continuous_const.add (continuous_id.mul continuous_const))

theorem edgeSet_isClosed (a b : ℝ × ℝ) : IsClosed (edgeSet a b) :=
  (edgeSet_isCompact a b).isClosed

/-- A single common neighborhood removes all members of a finite closed family
which do not contain the point. The incident subfamily is computed from membership. -/
theorem finite_closed_localization {X I : Type*} [TopologicalSpace X]
    (s : Finset I) (K : I → Set X) (hK : ∀ i ∈ s, IsClosed (K i)) (p : X) :
    ∃ U : Set X, IsOpen U ∧ p ∈ U ∧
      ∀ x ∈ U, (x ∈ ⋃ i ∈ s, K i ↔ ∃ i ∈ s, p ∈ K i ∧ x ∈ K i) := by
  classical
  let bad := s.filter (fun i => p ∉ K i)
  let U := (⋃ i ∈ bad, K i)ᶜ
  have hU : IsOpen U := (isClosed_biUnion_finset
    (fun i hi => hK i (Finset.mem_filter.mp hi).1)).isOpen_compl
  have hp : p ∈ U := by
    intro hp
    obtain ⟨i, hi, hpi⟩ := mem_iUnion₂.mp hp
    exact (Finset.mem_filter.mp hi).2 hpi
  refine ⟨U, hU, hp, ?_⟩
  intro x hx
  constructor
  · intro h
    obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.mp h
    have hpi : p ∈ K i := by
      by_contra hn
      exact hx (mem_iUnion₂.mpr ⟨i, Finset.mem_filter.mpr ⟨hi, hn⟩, hxi⟩)
    exact ⟨i, hi, hpi, hxi⟩
  · rintro ⟨i, hi, _, hxi⟩
    exact mem_iUnion₂.mpr ⟨i, hi, hxi⟩

/-- Applied to raw finite plane edges, this constructs the local incident-edge
identity instead of assuming it as certificate data. -/
theorem finite_edges_localization {I : Type*} (s : Finset I)
    (a b : I → ℝ × ℝ) (p : ℝ × ℝ) :
    ∃ r : ℝ, 0 < r ∧ ∀ x ∈ Metric.ball p r,
      (x ∈ ⋃ i ∈ s, edgeSet (a i) (b i) ↔
        ∃ i ∈ s, p ∈ edgeSet (a i) (b i) ∧ x ∈ edgeSet (a i) (b i)) := by
  obtain ⟨U, hU, hp, hloc⟩ := finite_closed_localization s
    (fun i => edgeSet (a i) (b i)) (fun i _ => edgeSet_isClosed (a i) (b i)) p
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hU p hp
  exact ⟨r, hr, fun x hx => hloc x (hball hx)⟩

/-- Every nonempty connected region avoiding the raw part boundaries has one
unique interior owner, derived from closedness, covering and interior disjointness. -/
theorem unique_interior_owner {X I : Type*} [TopologicalSpace X]
    (P : I → Set X) (hclosed : ∀ i, IsClosed (P i))
    (hdisjoint : Pairwise (fun i j => Disjoint (interior (P i)) (interior (P j))))
    (S : Set X) (hnonempty : S.Nonempty) (hconn : IsPreconnected S)
    (hcover : S ⊆ ⋃ i, P i) (havoid : ∀ i, Disjoint S (frontier (P i))) :
    ∃! i, S ⊆ interior (P i) := by
  classical
  obtain ⟨x, hx⟩ := hnonempty
  obtain ⟨i, hxi⟩ := mem_iUnion.mp (hcover hx)
  have inside : ∀ j, ∀ y ∈ S, y ∈ P j → y ∈ interior (P j) := by
    intro j y hy hyj
    by_contra hn
    have hf : y ∈ frontier (P j) := by
      rw [(hclosed j).frontier_eq]
      exact ⟨hyj, hn⟩
    exact Set.disjoint_left.mp (havoid j) hy hf
  have hpartition : S ⊆ interior (P i) ∪ (P i)ᶜ := by
    intro y hy
    by_cases h : y ∈ P i
    · exact Or.inl (inside i y hy h)
    · exact Or.inr h
  have hown : S ⊆ interior (P i) := by
    rcases hconn.subset_or_subset isOpen_interior (hclosed i).isOpen_compl
      (Set.disjoint_left.mpr (fun y hy hc => hc (interior_subset hy))) hpartition with hi | ho
    · exact hi
    · exact False.elim (ho hx hxi)
  refine ⟨i, hown, ?_⟩
  intro j hj
  by_contra hji
  exact Set.disjoint_left.mp (hdisjoint hji) (hj hx) (hown hx)

/-- The local ownership theorem uses only raw finite boundary edges. Boundary
avoidance in the neighborhood is reduced to the incident edges by construction. -/
theorem local_ownership_from_boundary_edges {I J : Type*}
    (P : I → Set (ℝ × ℝ)) (hclosed : ∀ i, IsClosed (P i))
    (hdisjoint : Pairwise (fun i j => Disjoint (interior (P i)) (interior (P j))))
    (s : Finset J) (a b : J → ℝ × ℝ)
    (hboundary : ∀ i, frontier (P i) ⊆ ⋃ j ∈ s, edgeSet (a j) (b j))
    (p : ℝ × ℝ) :
    ∃ r : ℝ, 0 < r ∧ ∀ S : Set (ℝ × ℝ), S.Nonempty → IsPreconnected S →
      S ⊆ Metric.ball p r → S ⊆ ⋃ i, P i →
      (∀ j ∈ s, p ∈ edgeSet (a j) (b j) → Disjoint S (edgeSet (a j) (b j))) →
      ∃! i, S ⊆ interior (P i) := by
  obtain ⟨r, hr, hloc⟩ := finite_edges_localization s a b p
  refine ⟨r, hr, ?_⟩
  intro S hS hconn hball hcover hlocal
  apply unique_interior_owner P hclosed hdisjoint S hS hconn hcover
  intro i
  apply Set.disjoint_left.mpr
  intro x hx hxf
  obtain ⟨j, hj, hpj, hxj⟩ := (hloc x (hball hx)).mp (hboundary i hxf)
  exact Set.disjoint_left.mp (hlocal j hj hpj) hx hxj

theorem left_endpoint_mem (a b : ℝ × ℝ) : a ∈ edgeSet a b := by
  refine ⟨0, ⟨le_refl 0, zero_le_one⟩, ?_⟩
  simp [GeometricSubdivision.edgePoint]

/-- For an injective closed vertex list whose distinct edges intersect only at
shared endpoints, the incident edges at a vertex are precisely its two neighbors. -/
theorem vertex_incidence {I : Type*} (v : I → ℝ × ℝ)
    (hv : Function.Injective v) (next : Equiv.Perm I)
    (hsimple : ∀ i j, i ≠ j →
      edgeSet (v i) (v (next i)) ∩ edgeSet (v j) (v (next j)) ⊆
        ({v i, v (next i)} : Set (ℝ × ℝ)) ∩ {v j, v (next j)})
    (k i : I) (hi : v k ∈ edgeSet (v i) (v (next i))) :
    i = k ∨ i = next.symm k := by
  by_cases h : k = i
  · exact Or.inl h.symm
  have hp := (hsimple k i h ⟨left_endpoint_mem (v k) (v (next k)), hi⟩).2
  simp only [mem_insert_iff, mem_singleton_iff] at hp
  rcases hp with h | h
  · exact Or.inl (hv h).symm
  · right
    have hki : k = next i := hv h
    simpa using (congrArg next.symm hki).symm

/-- The open neighborhood and the two incident segments are obtained from the
raw simple-edge conditions, not supplied as a local certificate. -/
theorem local_boundary_at_vertex {I : Type*} [Fintype I]
    (v : I → ℝ × ℝ) (hv : Function.Injective v) (next : Equiv.Perm I)
    (hsimple : ∀ i j, i ≠ j →
      edgeSet (v i) (v (next i)) ∩ edgeSet (v j) (v (next j)) ⊆
        ({v i, v (next i)} : Set (ℝ × ℝ)) ∩ {v j, v (next j)}) (k : I) :
    ∃ r : ℝ, 0 < r ∧ ∀ x ∈ Metric.ball (v k) r,
      (x ∈ ⋃ i, edgeSet (v i) (v (next i)) ↔
        x ∈ edgeSet (v k) (v (next k)) ∪ edgeSet (v (next.symm k)) (v k)) := by
  classical
  obtain ⟨r,hr,hloc⟩ := finite_edges_localization Finset.univ v (fun i => v (next i)) (v k)
  refine ⟨r,hr,?_⟩
  intro x hx
  constructor
  · intro h
    have hu : x ∈ ⋃ i ∈ (Finset.univ : Finset I), edgeSet (v i) (v (next i)) := by
      simpa using h
    obtain ⟨i,_,hi,hxi⟩ := (hloc x hx).mp hu
    rcases vertex_incidence v hv next hsimple k i hi with rfl | rfl
    · exact Or.inl hxi
    · exact Or.inr (by simpa using hxi)
  · rintro (h | h)
    · exact mem_iUnion.mpr ⟨k,h⟩
    · exact mem_iUnion.mpr ⟨next.symm k, by simpa using h⟩

/-- Away from listed vertices, simplicity isolates a single raw boundary edge. -/
theorem local_boundary_off_vertices {I : Type*} [Fintype I]
    (v : I → ℝ × ℝ) (next : Equiv.Perm I)
    (hsimple : ∀ i j, i ≠ j →
      edgeSet (v i) (v (next i)) ∩ edgeSet (v j) (v (next j)) ⊆
        ({v i, v (next i)} : Set (ℝ × ℝ)) ∩ {v j, v (next j)})
    (p : ℝ × ℝ) (hp : p ∈ ⋃ i, edgeSet (v i) (v (next i)))
    (hvertex : ∀ i, p ≠ v i) :
    ∃ k, ∃ r : ℝ, 0 < r ∧ ∀ x ∈ Metric.ball p r,
      (x ∈ ⋃ i, edgeSet (v i) (v (next i)) ↔ x ∈ edgeSet (v k) (v (next k))) := by
  classical
  obtain ⟨k,hpk⟩ := mem_iUnion.mp hp
  obtain ⟨r,hr,hloc⟩ := finite_edges_localization Finset.univ v (fun i => v (next i)) p
  refine ⟨k,r,hr,?_⟩
  intro x hx
  constructor
  · intro h
    have hu : x ∈ ⋃ i ∈ (Finset.univ : Finset I), edgeSet (v i) (v (next i)) := by
      simpa using h
    obtain ⟨i,_,hi,hxi⟩ := (hloc x hx).mp hu
    have hik : i = k := by
      by_contra hn
      have he := (hsimple i k hn ⟨hi,hpk⟩).1
      simp only [mem_insert_iff, mem_singleton_iff] at he
      exact he.elim (hvertex i) (hvertex (next i))
    simpa [hik] using hxi
  · intro h
    exact mem_iUnion.mpr ⟨k,h⟩

end PolygonDissection.LocalPolygonGeometry

#print axioms PolygonDissection.LocalPolygonGeometry.edgeSet_isCompact
#print axioms PolygonDissection.LocalPolygonGeometry.edgeSet_isClosed
#print axioms PolygonDissection.LocalPolygonGeometry.finite_closed_localization
#print axioms PolygonDissection.LocalPolygonGeometry.finite_edges_localization

#print axioms PolygonDissection.LocalPolygonGeometry.unique_interior_owner

#print axioms PolygonDissection.LocalPolygonGeometry.local_ownership_from_boundary_edges

#print axioms PolygonDissection.LocalPolygonGeometry.vertex_incidence
#print axioms PolygonDissection.LocalPolygonGeometry.local_boundary_at_vertex

#print axioms PolygonDissection.LocalPolygonGeometry.local_boundary_off_vertices
end

section
-- Source: PolygonDissection/ProblemNormalization.lean
-- Modified for Lean 4.32.2 by the RegularJordan port; upstream 757b4a18, Apache-2.0.
-- import hoisted: import Mathlib.Tactic.Linarith
-- import hoisted: import Mathlib.Tactic.Ring
-- import hoisted: import Mathlib.Tactic.FieldSimp
-- import hoisted: import PolygonDissection.ProblemStatement

/-!
Unbuilt draft. Core algebra for Gnorm; no local geometry dependencies.
Distance-square scaling implies affine interpolation, even for t outside [0,1].
The placement transport and measure/area bridge are separate obligations.
-/

namespace PolygonDissection.ProblemNormalization
open ProblemStatement

noncomputable section

def mix (a b : Plane) (t : ℝ) : Plane :=
  ((1-t)*a.1+t*b.1, (1-t)*a.2+t*b.2)

theorem sqDist_mix (z a b : Plane) (t : ℝ) :
    sqDist z (mix a b t) =
      (1-t)*sqDist z a+t*sqDist z b-t*(1-t)*sqDist a b := by
  dsimp [sqDist,mix]
  ring

theorem sqDist_mix_left (a b : Plane) (t : ℝ) :
    sqDist (mix a b t) a = t^2*sqDist a b := by
  dsimp [sqDist,mix]
  ring

theorem sqDist_mix_right (a b : Plane) (t : ℝ) :
    sqDist (mix a b t) b = (1-t)^2*sqDist a b := by
  dsimp [sqDist,mix]
  ring

theorem eq_of_sqDist_eq_zero {x y : Plane} (h : sqDist x y = 0) :
    x = y := by
  dsimp [sqDist] at h
  apply Prod.ext
  · by_contra hn
    have hp := sq_pos_of_ne_zero (sub_ne_zero.mpr hn)
    nlinarith [sq_nonneg (x.2-y.2)]
  · by_contra hn
    have hp := sq_pos_of_ne_zero (sub_ne_zero.mpr hn)
    nlinarith [sq_nonneg (x.1-y.1)]

/-- No continuity, bijectivity, or affine hypothesis is needed for this
algebraic implication. Positive scale is needed for injectivity, not here. -/
theorem preserves_mix (f : Plane → Plane) (k : ℝ)
    (h : ∀ x y, sqDist (f x) (f y) = k * sqDist x y)
    (a b : Plane) (t : ℝ) :
    f (mix a b t) = mix (f a) (f b) t := by
  apply eq_of_sqDist_eq_zero
  rw [sqDist_mix, h (mix a b t) a, h (mix a b t) b, h a b,
    sqDist_mix_left, sqDist_mix_right]
  ring

theorem rigid_preserves_mix (f : RigidMotion) (a b : Plane) (t : ℝ) :
    f.toEquiv (mix a b t) = mix (f.toEquiv a) (f.toEquiv b) t := by
  apply preserves_mix (f.toEquiv : Plane → Plane) 1
  intro x y
  simpa only [one_mul] using f.preserves x y

/-- The common scaling on both configurations cancels in the piece map.
This statement uses the actual squared-distance convention, not the
product metric. -/
def ScaleLaw (f : Plane → Plane) (k : ℝ) : Prop :=
  ∀ x y, sqDist (f x) (f y) = k * sqDist x y

theorem scaleLaw_comp (f g : Plane → Plane) (k l : ℝ)
    (hf : ScaleLaw f k) (hg : ScaleLaw g l) :
    ScaleLaw (g ∘ f) (l*k) := by
  intro x y
  change sqDist (g (f x)) (g (f y)) = (l*k)*sqDist x y
  rw [hg, hf]
  ring

theorem scaleLaw_symm (f : Plane ≃ Plane) (k : ℝ) (hk : k ≠ 0)
    (hf : ScaleLaw f k) :
    ScaleLaw f.symm k⁻¹ := by
  intro x y
  have h := hf (f.symm x) (f.symm y)
  simp only [Equiv.apply_symm_apply] at h
  rw [h]
  field_simp

/-- Transport a rigid motion using two coordinate changes of the same
nonzero squared-distance scale; there is no independent rescaling. -/
def transportMotion (L R : Plane ≃ Plane) (k : ℝ) (hk : k ≠ 0)
    (hL : ScaleLaw L k) (hR : ScaleLaw R k) (g : RigidMotion) :
    RigidMotion where
  toEquiv := (L.symm.trans g.toEquiv).trans R
  preserves := by
    intro x y
    change sqDist (R (g.toEquiv (L.symm x))) (R (g.toEquiv (L.symm y))) =
      sqDist x y
    rw [hR, g.preserves, scaleLaw_symm L k hk hL]
    field_simp

end
end PolygonDissection.ProblemNormalization
end

section
-- Source: PolygonDissection/ProjectedCyclicCongruence.lean
-- import hoisted: import PolygonDissection.OrientedArea

/-! Congruence of a projected face uses the cyclic endpoint
permutation. Translation contributes an exact finite difference. -/
namespace PolygonDissection.ProjectedCyclicCongruence

open OrientedArea
open scoped BigOperators

variable {K : Type*} [Field K]
variable {X : Type*} [Fintype X]

theorem sum_wedge_affine (next : Equiv.Perm X) (p : X → Point K)
    (a b c d : K) (h : Point K) :
    (∑ x, wedge (affine a b c d h (p x)) (affine a b c d h (p (next x)))) =
      (a*d-b*c) * (∑ x, wedge (p x) (p (next x))) := by
  simp_rw [wedge_affine]
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib]
  let term (x : X) := wedge h (linear a b c d (p x))
  change (∑ x, (a*d-b*c)*wedge (p x) (p (next x))) +
    (∑ x, term (next x)) - (∑ x, term x) = _
  rw [Equiv.sum_comp next term, add_sub_cancel_right, Finset.mul_sum]

/-- The two endpoint orders must match the sign of the determinant
on the entire face. The edge equivalence can be the actual C map. -/
theorem signed_congruent_sum {Y : Type*} [Fintype Y]
    (next : Equiv.Perm X) (edges : X ≃ Y) (p : X → Point K)
    (q r : Y → Point K) (a b c d : K) (h : Point K) (reflected : Bool)
    (hdet : a*d-b*c = if reflected then -1 else 1)
    (hend : ∀ x, (q (edges x),r (edges x)) =
      if reflected then (affine a b c d h (p (next x)), affine a b c d h (p x))
      else (affine a b c d h (p x), affine a b c d h (p (next x)))) :
    (∑ y, wedge (q y) (r y)) = ∑ x, wedge (p x) (p (next x)) := by
  rw [← Equiv.sum_comp edges (fun y => wedge (q y) (r y))]
  have hw (x : X) :
      wedge (q (edges x)) (r (edges x)) =
        (if reflected then -1 else 1) *
          wedge (affine a b c d h (p x)) (affine a b c d h (p (next x))) := by
    have he := congrArg (fun z : Point K × Point K => wedge z.1 z.2) (hend x)
    cases reflected
    · simpa using he
    · simp only [if_true, neg_one_mul] at he ⊢
      exact he.trans (wedge_swap _ _)
  change (∑ x, wedge (q (edges x)) (r (edges x))) = _
  simp_rw [hw]
  rw [← Finset.mul_sum, sum_wedge_affine next p, hdet]
  cases reflected <;> simp

end PolygonDissection.ProjectedCyclicCongruence

#print axioms PolygonDissection.ProjectedCyclicCongruence.signed_congruent_sum
end

section
-- Source: PolygonDissection/Research/RowGraph/Aligned.lean
-- import hoisted: import PolygonDissection.DirectedAngle
-- import hoisted: import Mathlib.Algebra.Field.Subfield.Basic

/-! # Projected area in a frame attached to a direction

Choose a linear projection on scalar coordinates. Rotating the frame
through an allowed angle does not change the projected alternating form.
The frame itself may have arbitrary real coefficients.
-/
namespace PolygonDissection.Research.RowGraph
open scoped Classical BigOperators ComplexConjugate Real
noncomputable section

namespace Aligned

open Complex (I)

/-- Rotation through a real angle in radians. -/
def rot (t : ℝ) : ℂ := Complex.exp (t * I)

@[simp] theorem re_rot (t) : (rot t).re = Real.cos t := Complex.exp_ofReal_mul_I_re _
@[simp] theorem im_rot (t) : (rot t).im = Real.sin t := Complex.exp_ofReal_mul_I_im _
@[simp] theorem rot_norm (t) : ‖rot t‖ = 1 := Complex.norm_exp_ofReal_mul_I _
@[simp] theorem rot_zero : rot 0 = 1 := by simp [rot]
@[simp] theorem rot_pi : rot π = -1 := Complex.exp_pi_mul_I
@[simp] theorem rot_tau : rot (2*π) = 1 := by
  rw [rot,Complex.ofReal_mul,Complex.ofReal_ofNat,Complex.exp_two_pi_mul_I]
theorem rot_add (s t) : rot (s+t) = rot s * rot t := by
  rw [rot,Complex.ofReal_add,add_mul,Complex.exp_add]; rfl
theorem rot_neg (s) : rot (-s) = conj (rot s) := by
  apply Complex.ext <;> simp
theorem unit_cancel {u : ℂ} (h : ‖u‖ = 1) : conj u * u = 1 := by
  rw [mul_comm,Complex.mul_conj,Complex.normSq_eq_norm_sq,h]
  norm_num

/-- Unit direction. The value at zero is irrelevant to all line sums. -/
def dir (z : ℂ) := rot z.arg
@[simp] theorem norm_dir (z) : ‖dir z‖ = 1 := rot_norm _
@[simp] theorem norm_dir_mul (z) : (‖z‖ : ℂ) * dir z = z := Complex.norm_mul_exp_arg_mul_I _

theorem dir_of_eq {z u : ℂ} {r : ℝ} (hr : 0 < r) (hu : ‖u‖ = 1)
    (e : z = (r : ℂ) * u) : dir z = u := by
  have h : ‖z‖ = r := by rw [e,norm_mul,hu,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hr]
  have g := norm_dir_mul z
  rw [h] at g
  exact mul_left_cancel₀ (by exact_mod_cast hr.ne' : (r : ℂ) ≠ 0) (g.trans e)

theorem dir_mul {u z : ℂ} (hu : ‖u‖ = 1) (hz : z ≠ 0) : dir (u*z) = u * dir z := by
  apply dir_of_eq (norm_pos_iff.mpr hz) (by rw [norm_mul,hu,norm_dir,mul_one])
  rw [mul_left_comm,norm_dir_mul]

theorem dir_neg {z : ℂ} (hz : z ≠ 0) : dir (-z) = -dir z := by
  simpa only [neg_one_mul] using dir_mul (u := -1) (by simp) hz

theorem dir_conj {z : ℂ} (hz : z ≠ 0) : dir (conj z) = conj (dir z) := by
  apply dir_of_eq (norm_pos_iff.mpr hz) (by rw [Complex.norm_conj,norm_dir])
  rw [← Complex.conj_ofReal ‖z‖,← map_mul,norm_dir_mul]

theorem dir_turn (u v : ℂ) : rot (DirectedAngle.turn u v) * dir u = dir v := by
  unfold DirectedAngle.turn dir
  rw [rot_add]
  split <;> simp only [rot_tau,rot_zero,mul_one,← rot_add,sub_add_cancel]

variable (A : Subfield ℝ)

/-- Rotation matrices over a real subfield, in units of π. -/
def allowed : AddSubgroup ℝ where
  carrier := {x | (rot (x * π)).re ∈ A ∧ (rot (x * π)).im ∈ A}
  add_mem' := by
    intro a b ha hb
    simp only [Set.mem_setOf_eq,add_mul,rot_add,Complex.mul_re,Complex.mul_im] at *
    exact ⟨A.sub_mem (A.mul_mem ha.1 hb.1) (A.mul_mem ha.2 hb.2),
      A.add_mem (A.mul_mem ha.1 hb.2) (A.mul_mem ha.2 hb.1)⟩
  zero_mem' := by simp [A.one_mem,A.zero_mem]
  neg_mem' := by
    intro a ha
    simp only [Set.mem_setOf_eq,neg_mul,rot_neg,Complex.conj_re,Complex.conj_im] at *
    exact ⟨ha.1,A.neg_mem ha.2⟩

theorem allowed_iff (x) : x ∈ allowed A ↔
    Real.cos (x * π) ∈ A ∧ Real.sin (x * π) ∈ A := by
  change (_ ∧ _) ↔ _
  simp only [re_rot,im_rot]

theorem one_allowed : (1 : ℝ) ∈ allowed A := by rw [allowed_iff]; simp [A.one_mem,A.zero_mem]

theorem all_allowed (x : ℝ) : x ∈ allowed ⊤ := ⟨trivial,trivial⟩

variable {A} (f : ℝ →ₗ[A] ℝ)

theorem hom {a : ℝ} (ha : a ∈ A) (t : ℝ) : f (a * t) = a * f t :=
  f.map_smul ⟨a,ha⟩ t

def det (z w : ℂ) := f z.re * f w.im - f z.im * f w.re

/-- Projection commutes with a change of aligned coordinates over A. -/
theorem det_unit {u : ℂ} (h : ‖u‖ = 1) (r : u.re ∈ A) (i : u.im ∈ A) (z w : ℂ) :
    det f (u*z) (u*w) = det f z w := by
  have t : u.re*u.re + u.im*u.im = 1 := by
    rw [← Complex.normSq_apply,Complex.normSq_eq_norm_sq,h,one_pow]
  simp only [det,Complex.mul_re,Complex.mul_im,map_sub,map_add,hom f r,hom f i]
  linear_combination (f z.re * f w.im - f z.im * f w.re) * t

/-- Twice the projected oriented area of a triangle from the origin,
in the frame where the unit vector u points to the right. -/
def form (u z w : ℂ) := det f (conj u*z) (conj u*w)

theorem rotate {v : ℂ} (h : ‖v‖ = 1) (u z w : ℂ) :
    form f (v*u) (v*z) (v*w) = form f u z w := by
  have e (p : ℂ) : conj (v*u) * (v*p) = conj u * p := by
    rw [map_mul,mul_mul_mul_comm,unit_cancel h,one_mul]
  rw [form,e,e,form]

theorem change_frame {t : ℝ} (ht : t ∈ allowed A) (u z w : ℂ) :
    form f (rot (t * π) * u) z w = form f u z w := by
  change _ ∧ _ at ht
  rw [form,map_mul,mul_assoc,mul_assoc]
  exact det_unit f (by rw [Complex.norm_conj,rot_norm]) (by rw [Complex.conj_re]; exact ht.1)
    (by rw [Complex.conj_im]; exact A.neg_mem ht.2) _ _

theorem reflect (u z w : ℂ) : form f (conj u) (conj z) (conj w) = -form f u z w := by
  simp only [form,← map_mul,det,Complex.conj_re,Complex.conj_im,map_neg]
  ring

theorem opposite (u z w : ℂ) : form f (-u) z w = form f u z w := by
  simpa using change_frame f (one_allowed A) u z w

theorem swap (u z w : ℂ) : form f u w z = -form f u z w := by
  unfold form det
  ring

theorem translate (u z w t : ℂ) :
    form f u (z+t) (w+t) = form f u z w + form f u t w - form f u t z := by
  simp only [form,det,mul_add,Complex.add_re,Complex.add_im,map_add]
  ring

def edge (z w : ℂ) := form f (dir (w-z)) z w

theorem form_self (u z : ℂ) : form f u z z = 0 := by
  unfold form det
  ring

@[simp] theorem edge_self (z : ℂ) : edge f z z = 0 := form_self f _ _

theorem reverse (z w : ℂ) : edge f w z = -edge f z w := by
  by_cases t : w = z
  · simp [t]
  rw [edge,← neg_sub w z,dir_neg (sub_ne_zero.mpr t),opposite,swap,edge]

theorem on_line {u z w : ℂ} (hu : ‖u‖ = 1) {r : ℝ} (e : w-z = (r : ℂ)*u) :
    edge f z w = form f u z w := by
  rcases lt_trichotomy 0 r with h|h|h
  · rw [edge,dir_of_eq h hu e]
  · have t := sub_eq_zero.mp (show w-z = 0 by rw [e,← h]; simp)
    rw [t,edge_self,form_self]
  rw [edge,dir_of_eq (neg_pos.mpr h) (show ‖-u‖ = 1 by rw [norm_neg,hu])
    (show w-z = ((-r : ℝ) : ℂ) * -u by rw [Complex.ofReal_neg,neg_mul_neg,e]),opposite]

theorem horizontal {u z w : ℂ} (hu : ‖u‖ = 1) {r : ℝ} (e : w-z = (r : ℂ)*u) :
    edge f z w = -(f (conj u * z).im * f r) := by
  have t : conj u * w = conj u * z + (r : ℂ) := by
    rw [eq_add_of_sub_eq' e,mul_add,mul_left_comm (conj u) (r : ℂ),unit_cancel hu,mul_one]
  rw [on_line f hu e,form,t]
  simp only [det,Complex.add_re,Complex.add_im,Complex.ofReal_re,Complex.ofReal_im,add_zero,map_add]
  ring

/-- Subdivision is additive even for an arbitrary scalar projection.
The three collinear edges are measured in one frame. -/
theorem subdivision (z w v : ℂ) {r : ℝ} (e : v-z = (r : ℂ)*(w-z)) :
    edge f z w + edge f w v = edge f z v := by
  let u := dir (w-z)
  have hu : ‖u‖ = 1 := norm_dir _
  have hw : w-z = (‖w-z‖ : ℂ)*u := (norm_dir_mul _).symm
  have hv : v-z = ((r * ‖w-z‖ : ℝ) : ℂ)*u := by
    rw [Complex.ofReal_mul,mul_assoc,← hw,e]
  have ew : v-w = ((r * ‖w-z‖ - ‖w-z‖ : ℝ) : ℂ)*u := by
    rw [Complex.ofReal_sub,sub_mul,← hv,← hw]; abel
  have im : (conj u*w).im = (conj u*z).im := by
    have x : conj u*w - conj u*z = (‖w-z‖ : ℂ) := by
      rw [← mul_sub,congrArg (conj u * ·) hw,mul_left_comm,unit_cancel hu,mul_one]
    exact sub_eq_zero.mp (show _ - _ = (0:ℝ) by rw [← Complex.sub_im,x,Complex.ofReal_im])
  rw [horizontal f hu hw,horizontal f hu ew,horizontal f hu hv,im,map_sub]
  ring


end Aligned
end
end PolygonDissection.Research.RowGraph
end
