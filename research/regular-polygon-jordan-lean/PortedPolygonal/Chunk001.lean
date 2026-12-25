-- MODIFIED source layout / imports for Lean 4.32.2 by the RegularJordan port.
-- Based on Kaito Ariga, kanicoro0/regular-polygon-dissection, 757b4a18eea87584707afe09edc34cd3d36325cd.
-- Apache-2.0. See the vendor license and attribution.
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.LocallyConvex.WithSeminorms
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Real.Basic
import Mathlib.Dynamics.PeriodicPts.Lemmas
import Mathlib.LinearAlgebra.Basis.Fin
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Topology.Connected.Clopen
import Mathlib.Topology.LocallyConstant.Basic
import PolygonDissection.ProblemStatement
import PortedPolygonal.Chunk000

section
-- Source: PolygonDissection/Research/RowGraph/Conductor.lean
-- import hoisted: import PolygonDissection.Research.RowGraph.UnitSigns

/-! # Classifying pairs with identical half-system signs

Suppose that n = pD and that gcd(m,n) divides D. Among the last
two representatives 1 + iD we can lose at most one to the prime p.
When p = 3 a second test uses the two representatives of 3 which
are units. This avoids any general surjectivity lemma for units.
-/
namespace PolygonDissection.Research.RowGraph
open scoped Classical
namespace UnitSigns
variable {m n a b d D p s : ℕ}

theorem same_residue (a i D : ℕ) : a ≡ a + i*D [MOD D] := by
  rw [Nat.modEq_iff_dvd' (by omega),Nat.add_sub_cancel_left]
  exact Nat.dvd_mul_left _ _

theorem Agree.lasts {i} (h : Agree m (p*D)) (hm : 3 ≤ m)
    (hp : p.Prime) (hd : m.gcd (p*D) ∣ D)
    (lo : p*D ≤ 2*(1+i*D)) (hi : 1+i*D < p*D) : p ∣ 1+i*D := by
  by_contra not_dvd
  have co := (Nat.coprime_add_mul_right_left 1 D i).mpr (Nat.coprime_one_left D)
  have u := ((hp.coprime_iff_not_dvd.mpr not_dvd).symm.mul_right co)
  exact not_upper hi lo ((h _ _ (Nat.coprime_one_left _) u
    ((same_residue 1 i D).of_dvd hd)).mp (upper_one hm))

theorem Agree.first_prime (h : Agree m (p*D)) (hm : 3 ≤ m)
    (hp : p.Prime) (hd : m.gcd (p*D) ∣ D) (large : 3 ≤ D) :
    p ≤ 3 ∧ p ∣ 1 + (p-1)*D := by
  have le := hp.two_le
  have e : p*D = (p-1)*D + D := by
    calc
      _ = (p-1+1)*D := by rw [Nat.sub_add_cancel (by omega)]
      _ = _ := by rw [add_mul,one_mul]
  have g : D ≤ (p-1)*D := by
    simpa only [one_mul] using Nat.mul_le_mul_right D (by omega : 1 ≤ p-1)
  have last := h.lasts (i := p-1) hm hp hd (by omega) (by omega)
  refine ⟨?_,last⟩
  by_contra! big
  have eq : p*D = (p-2)*D + 2*D := by
    calc
      _ = (p-2+2)*D := by rw [Nat.sub_add_cancel (by omega)]
      _ = _ := by rw [add_mul]
  have bound := Nat.mul_le_mul_right D (by omega : 2 ≤ p-2)
  have prev := h.lasts (i := p-2) hm hp hd (by omega) (by omega)
  have div := Nat.dvd_sub last prev
  rw [show (1 + (p - 1) * D) - (1 + (p - 2) * D) = D by omega] at div
  exact hp.ne_one (Nat.eq_one_of_dvd_one ((Nat.dvd_add_left (dvd_mul_of_dvd_right div _)).mp last))

theorem Agree.three (h : Agree m (3*D)) (hm : 3 ≤ m)
    (hd : m.gcd (3*D) ∣ D) (large : 3 ≤ D) : D = 4 := by
  have last : 3 ∣ 1 + 2*D := (h.first_prime hm Nat.prime_three hd large).2
  have copD := Nat.prime_three.coprime_iff_not_dvd.mpr (show ¬3 ∣ D by omega)
  have copM := Nat.prime_three.coprime_iff_not_dvd.mpr (show ¬3 ∣ m from fun e =>
    Nat.prime_three.coprime_iff_not_dvd.mp copD
      (dvd_trans (Nat.dvd_gcd e (Nat.dvd_mul_right 3 D)) hd))
  by_contra ne
  have large' : 6 < D := by omega
  have unit (i : ℕ) (hi : i = 1 ∨ i = 2) : (3 + i*D).Coprime (3*D) := by
    apply Nat.Coprime.mul_right
    · exact (Nat.prime_three.coprime_iff_not_dvd.mpr (by
        rcases hi with rfl|rfl <;> omega)).symm
    exact (Nat.coprime_add_mul_right_left _ _ _).mpr copD
  have pos := (h _ _ copM (unit 1 (.inl rfl)) ((same_residue 3 1 D).of_dvd hd)).mpr
    (upper_of_lt (by omega))
  exact not_upper (by omega : 3 + 2*D < 3*D) (by omega)
    ((h _ _ copM (unit 2 (.inr rfl)) ((same_residue 3 2 D).of_dvd hd)).mp pos)

theorem Agree.factor_prime {q} (h : Agree m n) (hm : 3 ≤ m) (hn : 3 ≤ n)
    (fac : n = q*(m.gcd n)) (hp : p.Prime) (div : p ∣ q) :
    (n = 12 ∧ m.gcd n ∣ 4) ∨ (p = 2 ∧ ¬4 ∣ n) := by
  obtain ⟨t,ht⟩ := div
  let D := t*(m.gcd n)
  have e : n = p*D := by rw [ht,mul_assoc] at fac; exact fac
  have hd : m.gcd (p*D) ∣ D := by rw [← e]; exact Nat.dvd_mul_left _ _
  have nz : 0 < D := Nat.pos_of_ne_zero (fun z => by rw [z,mul_zero] at e; omega)
  have large : 3 ≤ D := (h.factor hm hn).trans (Nat.le_of_dvd nz (by rwa [← e] at hd))
  have H : Agree m (p*D) := by rwa [← e]
  obtain ⟨le,last⟩ := H.first_prime hm hp hd large
  have l := hp.two_le
  rcases (by omega : p = 2 ∨ p = 3) with rfl|rfl
  · exact .inr ⟨rfl,by omega⟩
  have a := H.three hm hd large
  rw [← e,a] at hd
  exact .inl ⟨by rw [e,a],hd⟩

theorem Agree.twice (h : Agree m n) (hm : 3 ≤ m) (lt : m < n) (ne : ¬(n = 12 ∧ m.gcd n ∣ 4)) :
    n = 2*m ∧ ¬ 2 ∣ m := by
  have hn : 3 ≤ n := by omega
  have dm := Nat.gcd_dvd_left m n
  have lo := Nat.le_of_dvd (by omega : 0 < m) dm
  obtain ⟨q,hq⟩ := Nat.gcd_dvd_right m n
  rw [mul_comm] at hq
  have only (p : ℕ) (prime : p.Prime) (pd : p ∣ q) :=
    (h.factor_prime hm hn hq prime pd).resolve_left ne
  obtain ⟨p,hp,pd⟩ := Nat.exists_prime_and_dvd (n := q) (by
    intro one
    rw [one,one_mul] at hq
    omega)
  obtain ⟨rfl,four⟩ := only p hp pd
  obtain ⟨r,er⟩ := pd
  have r1 : r = 1 := by
    by_contra n1
    obtain ⟨p,hp,d⟩ := Nat.exists_prime_and_dvd n1
    have div : p ∣ q := by rw [er]; exact dvd_mul_of_dvd_right d _
    obtain ⟨rfl,_⟩ := only p hp div
    obtain ⟨u,hu⟩ := d
    apply four
    refine ⟨u * (m.gcd n),?_⟩
    rw [er,hu] at hq
    exact hq.trans (by rw [← Nat.mul_assoc 2 2 u,Nat.mul_assoc])
  rw [r1,mul_one] at er
  rw [er] at hq
  have eq : m.gcd n = m := by
    obtain ⟨u,hu⟩ := dm
    have upper : u < 2 := by
      apply Nat.lt_of_mul_lt_mul_left
      exact (hu.symm.trans_lt (lt.trans_eq hq)).trans_eq (mul_comm _ _)
    have one : u = 1 := by
      rcases (by omega : u = 0 ∨ u = 1) with rfl|e
      · rw [mul_zero] at hu; omega
      exact e
    rw [one,mul_one] at hu
    exact hu.symm
  rw [eq] at hq
  omega

/-- The test in the common divisor leaves exactly two candidates.
For the doubled odd order the unit m + 2 distinguishes m from 2m
as soon as 2 is below the midpoint of m. -/
theorem Agree.exceptions (h : Agree m n) (hm : 3 ≤ m) (lt : m < n) :
    (m = 3 ∧ n = 6) ∨ (m = 4 ∧ n = 12) := by
  by_cases tw : n = 12 ∧ m.gcd n ∣ 4
  · obtain ⟨rfl,d⟩ := tw
    have g := h.factor hm (by decide)
    have t := Nat.le_of_dvd (by decide : 0 < 4) d
    have e : m.gcd 12 = 4 := by
      by_contra z
      have y : m.gcd 12 = 3 := by omega
      rw [y] at d
      exact (by decide : ¬3 ∣ 4) d
    have v := Nat.gcd_dvd_left m 12
    rw [e] at v
    rcases (by omega : m = 4 ∨ m = 8) with rfl|rfl
    · exact .inr ⟨rfl,rfl⟩
    have cmp := h 5 1 (by decide) (by decide) (by decide)
    exact (show ¬(Upper 8 5 ↔ Upper 12 1) by unfold Upper; decide) cmp |>.elim
  obtain ⟨rfl,odd⟩ := h.twice hm lt tw
  by_cases three : m = 3
  · exact .inl ⟨three,by rw [three]⟩
  have cop2 : Nat.Coprime 2 m := Nat.prime_two.coprime_iff_not_dvd.mpr odd
  have unit : (2+m).Coprime (2*m) :=
    ((Nat.prime_two.coprime_iff_not_dvd.mpr (show ¬2 ∣ 2+m by omega)).symm.mul_right
      (Nat.coprime_add_self_left.mpr cop2))
  have same : 2 ≡ 2+m [MOD m.gcd (2*m)] :=
    Nat.ModEq.of_dvd (Nat.gcd_dvd_left _ _) (by simp [Nat.ModEq])
  exact (not_upper (by omega : 2+m < 2*m) (by omega)
    ((h 2 (2+m) cop2 unit same).mp (upper_of_lt (by omega)))).elim

theorem classification (hm : 3 ≤ m) (lt : m < n) :
    (m = 3 ∧ n = 6) ∨ (m = 4 ∧ n = 12) ∨
    ∃ s, s.Coprime (4*(m*n)) ∧ ¬(Upper m s ↔ Upper n s) := by
  by_cases same : Agree m n
  · exact (same.exceptions hm lt).elim Or.inl (fun h => .inr (.inl h))
  exact .inr (.inr (witness same))

end UnitSigns
end PolygonDissection.Research.RowGraph
end

section
-- Source: PolygonDissection/Research/RowGraph/PairPeriod.lean
-- import hoisted: import Mathlib.Dynamics.PeriodicPts.Lemmas
-- import hoisted: import PolygonDissection.LeafPairTransport

/-! # Endpoints as half-periods of a product of two involutions

For a port fixed by I, the product T = I ∘ C runs along a chain
and back. The only possible second fixed port lies exactly half
a period away. If C is free, no period starting here can be odd.
This does not require finiteness of the port set.
-/
namespace PolygonDissection.Research.RowGraph
open Function LeafPairTransport
noncomputable section

namespace PairPeriod

variable {X : Type*} (C I : X → X) (c : Involutive C) (i : Involutive I)
local notation "T" => I ∘ C

include c i

/-- Reflecting after n steps retraces them. -/
theorem reverse (x : X) (n : ℕ) : (T)^[n] (I ((T)^[n] x)) = I x := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [iterate_succ_apply,iterate_succ_apply' _ n x]
    simpa only [comp_apply,i _,c _] using ih

theorem fixed (a : Leaf I) (n : ℕ) :
    I ((T)^[n] a.val) = (T)^[n] a.val ↔ IsPeriodicPt (T) (2*n) a.val := by
  change _ ↔ (T)^[2*n] a.val = a.val
  rw [two_mul,iterate_add_apply,← (i.injective.comp c.injective |>.iterate n).eq_iff,
    reverse C I c i,a.property,eq_comm]

theorem even (free : ∀ x, C x ≠ x) (a : Leaf I) :
    Even (minimalPeriod (T) a.val) := by
  rcases Nat.even_or_odd (minimalPeriod (T) a.val) with ev|⟨n,h⟩
  · exact ev
  have eq := isPeriodicPt_minimalPeriod (T) a.val
  rw [h] at eq
  have e : (T)^[n] ((T) ((T)^[n] a.val)) = (T)^[n] (I ((T)^[n] a.val)) := by
    rw [reverse C I c i,a.property,← iterate_succ_apply' (T) n a.val,← iterate_add_apply,
      show n+(n+1) = 2*n+1 by omega]
    exact eq
  exact (free _ (i.injective ((i.injective.comp c.injective |>.iterate n) e))).elim

/-- A reduced alternating word traces an iterate or its reflection. -/
theorem index (a : Leaf I) {y : X} (path : Reach C I a.val y) :
    ∃ n : ℕ, (T)^[n] a.val = y ∨ I ((T)^[n] a.val) = y := by
  induction path with
  | refl => exact ⟨0,.inl rfl⟩
  | tail _ step ih =>
    obtain ⟨n,rfl|rfl⟩ := ih
    · rcases step with rfl|rfl
      · exact ⟨n+1,.inr (by rw [iterate_succ_apply',comp_apply,i])⟩
      exact ⟨n,.inr rfl⟩
    rcases step with rfl|rfl
    · cases n with
      | zero => exact ⟨1,.inr (by simp [i _,a.property])⟩
      | succ n => exact ⟨n,.inl (by rw [iterate_succ_apply',comp_apply,i,c])⟩
    exact ⟨n,.inl (i _).symm⟩

/-- Consequence of having two distinct reachable endpoints, with
no finiteness, freeness or chosen itinerary. -/
theorem half (a b : Leaf I) (ne : b ≠ a) (path : Reach C I a.val b.val) :
    ∃ n : ℕ, 0 < n ∧ 2*n = minimalPeriod (T) a.val ∧ (T)^[n] a.val = b.val := by
  obtain ⟨k,h⟩ := index C I c i a path
  have e := h.elim id (fun t => i.injective (t.trans b.property.symm))
  have nz {j : ℕ} (u : (T)^[j] a.val = b.val) : 0 < j :=
    Nat.pos_of_ne_zero fun t => ne (Subtype.ext (t ▸ u : (T)^[0] a.val = b.val).symm)
  have per {j : ℕ} (u : (T)^[j] a.val = b.val) : IsPeriodicPt (T) (2*j) a.val :=
    (fixed C I c i a j).mp (by rw [u,b.property])
  have pos := (per e).minimalPeriod_pos (Nat.mul_pos (by decide) (nz e))
  let n := k % minimalPeriod (T) a.val
  have t : (T)^[n] a.val = b.val :=
    ((isPeriodicPt_minimalPeriod _ _).iterate_mod_apply k).trans e
  exact ⟨n,nz t,Nat.eq_of_dvd_of_lt_two_mul (by have := nz t; omega)
    (per t).minimalPeriod_dvd (Nat.mul_lt_mul_of_pos_left (Nat.mod_lt _ pos) (by decide)),t⟩

omit c i in
theorem reach (x : X) (n : ℕ) : Reach C I x ((T)^[n] x) := by
  induction n with
  | zero => exact .refl
  | succ n ih =>
    rw [iterate_succ_apply']
    have left : Reach C I x (C ((T)^[n] x)) := ih.tail (.inl rfl)
    exact left.tail (.inr rfl)

/-- A pointwise test, including nonperiodic paths and allowing both
involutions to have fixed points. -/
theorem criterion (a : Leaf I) :
    (∃! b : Leaf I, b ≠ a ∧ Reach C I a.val b.val) ↔
      0 < minimalPeriod (T) a.val ∧ Even (minimalPeriod (T) a.val) := by
  constructor
  · rintro ⟨b,⟨ne,path⟩,_⟩
    obtain ⟨n,pos,eq,_⟩ := half C I c i a b ne path
    exact ⟨by omega,⟨n,by omega⟩⟩
  rintro ⟨pos,n,e⟩
  have m : minimalPeriod (T) a.val = 2*n := by omega
  have fix := (fixed C I c i a n).mpr (m ▸ isPeriodicPt_minimalPeriod (T) a.val)
  refine ⟨⟨_,fix⟩,⟨fun t => ?_,reach C I _ _⟩,?_⟩
  · exact not_isPeriodicPt_of_pos_of_lt_minimalPeriod (n := n) (by omega)
      (by omega : n < minimalPeriod (T) a.val) (congrArg Subtype.val t)
  rintro b ⟨ne,path⟩
  obtain ⟨k,_,eq,step⟩ := half C I c i a b ne path
  exact Subtype.ext (show (T)^[n] a.val = b.val by rwa [show n = k by omega]).symm

theorem finite [Finite X] (free : ∀ x, C x ≠ x) : UniqueOther C I :=
  fun a => (criterion C I c i a).mpr ⟨minimalPeriod_pos_of_mem_periodicPts
    ((i.injective.comp c.injective).mem_periodicPts _), even C I c i free a⟩

end PairPeriod
end
end PolygonDissection.Research.RowGraph
end

section
-- Source: PolygonDissection/Research/RowGraph/VisualAngle.lean
-- Modified for Lean 4.32.2 by the RegularJordan port; upstream 757b4a18, Apache-2.0.
-- import hoisted: import PolygonDissection.DirectedAngle
-- import hoisted: import PolygonDissection.Research.RowGraph.ChordSum
-- import hoisted: import Mathlib.Analysis.LocallyConvex.Separation
-- import hoisted: import Mathlib.Analysis.LocallyConvex.WithSeminorms

/-! # Angles subtended by two sides of a polygon

Separate disjoint sides to put all four differences in one open
half-plane. Their argument differences then commute over the reals.
Across a common endpoint the discrepancy is exactly the signed turn.
-/
namespace PolygonDissection.Research.RowGraph.Secant
open DirectedAngle Equiv Finset
open scoped Classical BigOperators Real
noncomputable section

/-- Signed angle in (-π, π]. -/
def swing (u v : ℂ) : ℝ := π - turn v (-u)

variable {u v z : ℂ}

theorem swing_arg (hu : u ≠ 0) (lt : -π < v.arg-u.arg) (le : v.arg-u.arg ≤ π) :
    swing u v = v.arg-u.arg := by
  have h : turn v (-u) = π - (v.arg-u.arg) := by
    apply eq_of_phase (turn_range _ _) ⟨by linarith,by linarith⟩
    rw [turn_coe,Complex.arg_neg_coe_angle hu,Real.Angle.coe_sub,Real.Angle.coe_sub]
    abel
  rw [swing,h,sub_sub_cancel]

theorem swing_mul (hz : z ≠ 0) (hu : u ≠ 0) (hv : v ≠ 0) :
    swing (z*u) (z*v) = swing u v := by
  rw [swing,← mul_neg,turn_mul z _ _ hz hv (neg_ne_zero.mpr hu),swing]

theorem swing_chart (h : 0 < (z*u).re) (k : 0 < (z*v).re) :
    swing u v = (z*v).arg - (z*u).arg := by
  obtain ⟨hz,hu⟩ := mul_ne_zero_iff.mp (show z*u ≠ 0 by rintro e; simp [e] at h)
  have hv : v ≠ 0 := by rintro rfl; simp at k
  have a := abs_lt.mp (Complex.abs_arg_lt_pi_div_two_iff.mpr (.inl h))
  have b := abs_lt.mp (Complex.abs_arg_lt_pi_div_two_iff.mpr (.inl k))
  rw [← swing_mul hz hu hv]
  exact swing_arg (mul_ne_zero hz hu) (by linarith) (by linarith)

theorem chart (l : ℂ →L[ℝ] ℝ) : ∃ z : ℂ, ∀ u, (z*u).re = l u := by
  refine ⟨⟨l 1,-l Complex.I⟩,fun u => ?_⟩
  have e : u.re • (1:ℂ) + u.im • Complex.I = u := by apply Complex.ext <;> simp
  conv_rhs => rw [← e,map_add,map_smul,map_smul]
  change l 1*u.re- -l Complex.I*u.im = u.re*l 1 + u.im*l Complex.I
  ring

theorem compact (x y : ℂ) : IsCompact (segment ℝ x y) := by
  rw [segment_eq_image]
  exact isCompact_Icc.image (by fun_prop)

/-- The angle from x to y seen from a. -/
def visual (a x y : ℂ) := swing (x-a) (y-a)

theorem reciprocity {a b x y : ℂ}
    (h : Disjoint (segment ℝ a b) (segment ℝ x y)) :
    visual a x y - visual b x y = visual x a b - visual y a b := by
  obtain ⟨l,r,s,f,t,g⟩ := geometric_hahn_banach_compact_closed (convex_segment a b)
    (compact ..) (convex_segment x y) (compact ..).isClosed h
  obtain ⟨z,p⟩ := chart l
  have pos {i j} (hi : i ∈ segment ℝ a b) (hj : j ∈ segment ℝ x y) :
      0 < (z*(j-i)).re := by
    rw [p,map_sub]
    exact sub_pos.mpr ((f _ hi).trans (t.trans (g _ hj)))
  have draw {i} (hi : i ∈ segment ℝ a b) : visual i x y =
      (z*(y-i)).arg - (z*(x-i)).arg :=
    swing_chart (pos hi (left_mem_segment ..)) (pos hi (right_mem_segment ..))
  have rev {j} (hj : j ∈ segment ℝ x y) : visual j a b =
      (z*(j-b)).arg - (z*(j-a)).arg := by
    rw [visual,swing_chart (z := -z)] <;> simp only [neg_mul,← mul_neg,neg_sub]
    · exact pos (left_mem_segment ..) hj
    exact pos (right_mem_segment ..) hj
  rw [draw (left_mem_segment ..),draw (right_mem_segment ..),rev (left_mem_segment ..),
    rev (right_mem_segment ..)]
  ring

/-- Two nonzero vectors that do not point in opposite directions
have a common choice of positive horizontal coordinate. -/
theorem common_frame {u v : ℂ} (h : (0:ℂ) ∉ segment ℝ u v) :
    ∃ z : ℂ, 0 < (z*u).re ∧ 0 < (z*v).re := by
  obtain ⟨l,_,p,t⟩ := geometric_hahn_banach_point_closed (convex_segment _ _) (compact ..).isClosed h
  obtain ⟨z,k⟩ := chart l
  rw [map_zero] at p
  exact ⟨z,by rw [k]; exact p.trans (t _ (left_mem_segment ..)),
    by rw [k]; exact p.trans (t _ (right_mem_segment ..))⟩

theorem junction {a b c : ℂ} (h : (0:ℂ) ∉ segment ℝ (b-a) (c-b)) :
    visual a b c + visual c a b = swing (b-a) (c-b) := by
  obtain ⟨z,u,v⟩ := common_frame h
  have w : 0 < (z*(c-a)).re := by
    rw [← sub_add_sub_cancel c b a,mul_add,Complex.add_re]
    exact add_pos v u
  have e : visual c a b = (z*(c-b)).arg - (z*(c-a)).arg := by
    rw [visual,swing_chart (z := -z)] <;> simp only [neg_mul,← mul_neg,neg_sub]
    · exact w
    exact v
  rw [e,visual,swing_chart u w,swing_chart u v]
  ring

theorem straight_test {a b c : ℂ} (ha : a ≠ b) (hc : c ≠ b)
    (same : ∀ x ∈ segment ℝ a b, x ∈ segment ℝ b c → x = b) :
    (0 : ℂ) ∉ segment ℝ (b-a) (c-b) := by
  rintro ⟨s,t,u,v,e,h⟩
  have eq : s • a + t • b = s • b + t • c := by
    rw [smul_sub,smul_sub] at h
    linear_combination (norm := abel) -h
  have m := same _ ⟨s,t,u,v,e,rfl⟩ (eq.symm ▸ (show s • b + t • c ∈ segment ℝ b c from ⟨s,t,u,v,e,rfl⟩))
  have add : s • b + t • b = b := by rw [← add_smul,e,one_smul]
  have z : s = 0 := by
    have a' := add_right_cancel (m.trans add.symm)
    exact (smul_eq_zero.mp (show s • (a-b) = 0 by rw [smul_sub,a',sub_self])).resolve_right
      (sub_ne_zero.mpr ha)
  have t1 : t = 1 := by simpa [z] using e
  exact hc (by simpa [z,t1] using eq.symm.trans m)

end
end PolygonDissection.Research.RowGraph.Secant
end

section
-- Source: PolygonDissection/TargetCornerOwnership.lean
-- Modified for Lean 4.32.2 by the RegularJordan port; upstream 757b4a18, Apache-2.0.
-- import hoisted: import PolygonDissection.ProblemStatement
-- import hoisted: import Mathlib.Tactic.FinCases

/-! Corner ownership for the normalized problem. No boundary-angle
formalization or simple-polygon premise is needed for this metric step.
Draft pending Lean build and audit. -/
open Set
namespace PolygonDissection.TargetCornerOwnership
open ProblemStatement
noncomputable section

def corner (a : ℝ) (i : Fin 3) : Plane :=
  if i.val = 0 then (0,0) else if i.val = 1 then (a,0)
  else (a/2,Real.sqrt 3*a/2)

theorem corner_mem (a : ℝ) (i : Fin 3) : corner a i ∈ triangle a := by
  apply subset_convexHull ℝ
  fin_cases i <;> simp [corner]

theorem corner_dist (a : ℝ) (i j : Fin 3) (hne : i ≠ j) :
    sqDist (corner a i) (corner a j) = a^2 := by
  have hsq : (Real.sqrt 3)^2 = (3 : ℝ) := Real.sq_sqrt (by norm_num)
  have hh : (Real.sqrt 3*a)^2 = 3*a^2 := by
    rw [mul_pow,hsq]
  fin_cases i <;> fin_cases j <;> (try norm_num [corner,sqDist] at hne) <;> norm_num [corner,sqDist] <;> nlinarith [hh]

theorem square_diameter (p q : Plane) (hp : p ∈ square 1) (hq : q ∈ square 1) :
    sqDist p q ≤ 2 := by
  change 0 ≤ p.1 ∧ p.1 ≤ 1 ∧ 0 ≤ p.2 ∧ p.2 ≤ 1 at hp
  change 0 ≤ q.1 ∧ q.1 ≤ 1 ∧ 0 ≤ q.2 ∧ q.2 ≤ 1 at hq
  have hx : (p.1-q.1)^2 ≤ 1 := by
    have ha : 0 ≤ 1-(p.1-q.1) := by linarith [hp.2.1,hq.1]
    have hb : 0 ≤ 1+(p.1-q.1) := by linarith [hp.1,hq.2.1]
    nlinarith [mul_nonneg ha hb]
  have hy : (p.2-q.2)^2 ≤ 1 := by
    have ha : 0 ≤ 1-(p.2-q.2) := by linarith [hp.2.2.2,hq.2.2.1]
    have hb : 0 ≤ 1+(p.2-q.2) := by linarith [hp.2.2.1,hq.2.2.2]
    nlinarith [mul_nonneg ha hb]
  dsimp [sqDist]
  linarith

theorem normalized_side_sq_gt_two : 2 < unitAreaSide^2 := by
  have h3 : 0 < Real.sqrt 3 := Real.sqrt_pos.2 (by norm_num)
  have h3sq : (Real.sqrt 3)^2 = (3 : ℝ) := Real.sq_sqrt (by norm_num)
  have h3lt : Real.sqrt 3 < 2 := by nlinarith
  have hr : 0 < Real.sqrt (Real.sqrt 3) := Real.sqrt_pos.2 h3
  have hrsq : (Real.sqrt (Real.sqrt 3))^2 = Real.sqrt 3 :=
    Real.sq_sqrt h3.le
  have hprod : unitAreaSide^2 * Real.sqrt 3 = 4 := by
    rw [← hrsq,← mul_pow]
    have h : unitAreaSide * Real.sqrt (Real.sqrt 3) = 2 := by
      unfold unitAreaSide
      exact div_mul_cancel₀ _ (ne_of_gt hr)
    rw [h]
    norm_num
  by_contra hn
  have hle := mul_le_mul_of_nonneg_right (le_of_not_gt hn) h3.le
  rw [hprod] at hle
  linarith

/-- Any piece which fits rigidly into the unit square contains at most
one of the three standard triangle corners. -/
theorem distinct_corners_not_same_piece (a : ℝ) (ha : 2 < a^2)
    (P : Set Plane) (f : RigidMotion) (hfit : f.toEquiv '' P ⊆ square 1)
    (i j : Fin 3) (hne : i ≠ j) (hi : corner a i ∈ P) (hj : corner a j ∈ P) : False := by
  have hd := square_diameter (f.toEquiv (corner a i)) (f.toEquiv (corner a j))
    (hfit ⟨_,hi,rfl⟩) (hfit ⟨_,hj,rfl⟩)
  rw [f.preserves,corner_dist a i j hne] at hd
  linarith

/-- For an at-most-three common dissection, exactly three pieces are
forced and every target corner has exactly one owner. The equivalence
also identifies the unique corner of each piece, with no angle facts. -/
theorem corner_owners {m : ℕ} (hm : m ≤ 3)
    (P : Fin m → Set Plane) (f : Fin m → RigidMotion)
    (hT : (⋃ i, P i) = triangle unitAreaSide)
    (hS : (⋃ i, (f i).toEquiv '' P i) = square 1) :
    m = 3 ∧ ∃ e : Fin 3 ≃ Fin m,
      ∀ i j, corner unitAreaSide i ∈ P j ↔ e i = j := by
  classical
  have hf (j : Fin m) : (f j).toEquiv '' P j ⊆ square 1 := by
    intro x hx
    rw [← hS]
    exact mem_iUnion.mpr ⟨j,hx⟩
  have hex (i : Fin 3) : ∃ j, corner unitAreaSide i ∈ P j := by
    have h := corner_mem unitAreaSide i
    rw [← hT] at h
    exact mem_iUnion.mp h
  choose g hg using hex
  have hdistinct (i j : Fin 3) (k : Fin m)
      (hi : corner unitAreaSide i ∈ P k) (hj : corner unitAreaSide j ∈ P k) :
      i = j := by
    by_contra hn
    exact distinct_corners_not_same_piece _ normalized_side_sq_gt_two _ _ (hf k) i j hn hi hj
  have hinj : Function.Injective g := by
    intro i j hij
    exact hdistinct i j (g j) (hij ▸ hg i) (hg j)
  have hc := Fintype.card_le_of_injective g hinj
  simp only [Fintype.card_fin] at hc
  have heq : m = 3 := by omega
  subst m
  let e := Equiv.ofBijective g (Finite.injective_iff_bijective.mp hinj)
  refine ⟨rfl,e,fun i j => ⟨?_,?_⟩⟩
  · intro h
    obtain ⟨k,hk⟩ := e.surjective j
    have hk' : g k = j := hk
    have hi := hdistinct i k j h (hk' ▸ hg k)
    rw [hi,hk]
  · intro h
    change g i = j at h
    exact h ▸ hg i

theorem common_dissection_corner_owners {kind : Set Plane → Prop} {m : ℕ}
    (hm : m ≤ 3) (h : CommonDissection kind (triangle unitAreaSide) (square 1) m) :
    m = 3 ∧ ∃ P : Fin m → Set Plane, ∃ f : Fin m → RigidMotion,
      (∀ i, kind (P i)) ∧ (⋃ i, P i) = triangle unitAreaSide ∧
      (⋃ i, (f i).toEquiv '' P i) = square 1 ∧
      Pairwise (fun i j => Disjoint (interior (P i)) (interior (P j))) ∧
      Pairwise (fun i j => Disjoint (interior ((f i).toEquiv '' P i))
        (interior ((f j).toEquiv '' P j))) ∧
      ∃ e : Fin 3 ≃ Fin m, ∀ i j, corner unitAreaSide i ∈ P j ↔ e i = j := by
  obtain ⟨P,f,hkind,hT,hS,hdisT,hdisS⟩ := h
  obtain ⟨hthree,e,he⟩ := corner_owners hm P f hT hS
  exact ⟨hthree,P,f,hkind,hT,hS,hdisT,hdisS,e,he⟩

end
end PolygonDissection.TargetCornerOwnership
end

section
-- Source: PolygonDissection/TargetScaleFunctional.lean
-- import hoisted: import PolygonDissection.ScalarDescent

/-! Separate the two target scales without importing the cyclotomic
matrix construction. The original scale API remains in the same namespace. -/
namespace PolygonDissection.RationalAngleScales

def scales (a : ℝ) : Fin 2 → ℝ := ![1,a]

theorem independent_scales (K : Subfield ℝ) (a : ℝ) (ha : a ∉ K) :
    LinearIndependent K (scales a) := by
  apply (LinearIndependent.pair_iff' (one_ne_zero : (1 : ℝ) ≠ 0)).mpr
  intro k hk
  have he : (k : ℝ) = a := by simpa [Subfield.smul_def] using hk
  exact ha (he ▸ k.property)

theorem target_functional (K : Subfield ℝ) (a : ℝ) (ha : a ∉ K) :
    ∃ ℓ : ℝ →ₗ[K] K, ℓ 1 = 0 ∧ ℓ a = 1 := by
  obtain ⟨ℓ,h⟩ := ScalarDescent.exists_coordinate_functional _ (independent_scales K a ha) 1
  exact ⟨ℓ,by simpa [scales] using h 0,by simpa [scales] using h 1⟩

end PolygonDissection.RationalAngleScales
end

section
-- Source: PolygonDissection/TargetSimpleSquare.lean
-- Modified for Lean 4.32.2 by the RegularJordan port; upstream 757b4a18, Apache-2.0.
-- import hoisted: import PolygonDissection.ProblemStatement
-- import hoisted: import Mathlib.Tactic.FinCases

namespace PolygonDissection.TargetSimpleSquare
open Set ProblemStatement

private theorem horizontal (y : ℝ) :
    segment ℝ ((0 : ℝ), y) (1, y) = Icc (0 : ℝ) 1 ×ˢ {y} := by
  have he (t : ℝ) : (1-t) • ((0 : ℝ), y) + t • ((1 : ℝ), y) = (t,y) := by
    apply Prod.ext <;> simp [Prod.smul_mk] <;> ring
  rw [segment_eq_image]
  ext p
  simp only [he, mem_image, mem_prod, mem_singleton_iff]
  constructor
  · rintro ⟨t,ht,rfl⟩
    exact ⟨ht,rfl⟩
  · exact fun h => ⟨p.1,h.1,Prod.ext rfl h.2.symm⟩

private theorem vertical (x : ℝ) :
    segment ℝ (x, (0 : ℝ)) (x, 1) = {x} ×ˢ Icc (0 : ℝ) 1 := by
  have he (t : ℝ) : (1-t) • (x, (0 : ℝ)) + t • (x, (1 : ℝ)) = (x,t) := by
    apply Prod.ext <;> simp [Prod.smul_mk] <;> ring
  rw [segment_eq_image]
  ext p
  simp only [he, mem_image, mem_prod, mem_singleton_iff]
  constructor
  · rintro ⟨t,ht,rfl⟩
    exact ⟨rfl,ht⟩
  · exact fun h => ⟨p.2,h.2,Prod.ext h.1.symm rfl⟩

def corners : Fin 4 → Plane := ![(0,0),(1,0),(1,1),(0,1)]

private def sides : Fin 4 → Set Plane :=
  ![Icc (0 : ℝ) 1 ×ˢ {(0 : ℝ)}, {(1 : ℝ)} ×ˢ Icc (0 : ℝ) 1,
    Icc (0 : ℝ) 1 ×ˢ {(1 : ℝ)}, {(0 : ℝ)} ×ˢ Icc (0 : ℝ) 1]

private theorem edge_eq (i : Fin 4) : edge corners i = sides i := by
  fin_cases i
  · exact horizontal 0
  · exact vertical 1
  · change segment ℝ ((1 : ℝ),(1 : ℝ)) (0,1) = _
    rw [segment_symm]
    exact horizontal 1
  · change segment ℝ ((0 : ℝ),(1 : ℝ)) (0,0) = _
    rw [segment_symm]
    exact vertical 0

theorem square_eq_prod : square 1 = Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 := by
  ext p
  simp only [square, mem_setOf_eq, mem_prod, mem_Icc]
  tauto

private theorem frontier_eq : frontier (square 1) = ⋃ i, sides i := by
  rw [square_eq_prod, frontier_prod_eq, frontier_Icc (by norm_num), isClosed_Icc.closure_eq]
  ext p
  simp only [mem_union, mem_prod, mem_insert_iff, mem_singleton_iff, mem_iUnion]
  constructor
  · rintro (⟨hx,hy|hy⟩ | ⟨hx|hx,hy⟩)
    · exact ⟨0,hx,hy⟩
    · exact ⟨2,hx,hy⟩
    · exact ⟨3,hx,hy⟩
    · exact ⟨1,hx,hy⟩
  · rintro ⟨i,hi⟩
    fin_cases i
    · exact Or.inl ⟨hi.1,Or.inl hi.2⟩
    · exact Or.inr ⟨Or.inr hi.1,hi.2⟩
    · exact Or.inl ⟨hi.1,Or.inr hi.2⟩
    · exact Or.inr ⟨Or.inl hi.1,hi.2⟩

theorem simple_unit_square : SimplePolygon (square 1) := by
  have hc : IsCompact (square 1) := by
    rw [square_eq_prod]
    exact isCompact_Icc.prod isCompact_Icc
  refine ⟨hc, ?_, 4, by decide, corners, ?_, ?_, ?_⟩
  · rw [square_eq_prod, interior_prod_eq, interior_Icc]
    exact ⟨(1/2,1/2),by norm_num⟩
  · intro i j h
    have h1 := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    fin_cases i <;> fin_cases j <;> (try norm_num [corners, Prod.mk.injEq] at h1) <;>
      (try norm_num [corners, Prod.mk.injEq] at h2) <;> norm_num [corners, Prod.mk.injEq]
  · simpa only [edge_eq] using frontier_eq
  · intro i j hne p hp
    rw [edge_eq,edge_eq] at hp
    obtain ⟨x,y⟩ := p
    fin_cases i <;> fin_cases j <;>
      (try norm_num [next] at hne) <;>
      (try norm_num [sides, corners, next, mem_inter_iff, mem_prod, mem_singleton_iff, Prod.mk.injEq] at hp) <;>
      norm_num [sides, corners, next, mem_inter_iff, mem_prod, mem_singleton_iff, Prod.mk.injEq] <;>
      aesop

end PolygonDissection.TargetSimpleSquare

#print axioms PolygonDissection.TargetSimpleSquare.simple_unit_square
end

section
-- Source: PolygonDissection/LeafComponentCount.lean
-- import hoisted: import PolygonDissection.LeafCountCore
-- import hoisted: import PolygonDissection.LeafSlotPairing
-- import hoisted: import PolygonDissection.ReducedIncidence

/-! The existing incidence theorem discharges the only graph estimate
of the independently checkable finite leaf count. -/
namespace PolygonDissection.LeafComponentCount
open LeafPairTransport
universe u

theorem edgeLowerBound : LeafCountCore.EdgeLowerBound.{u} := by
  intro V E _ _ r u v hconn
  classical
  exact ReducedIncidence.connected_edge_lower_bound (K := ℚ) r u v hconn

theorem component_leaf_count {X : Type u} [Fintype X]
    (C I : X → X) (hC : Function.Involutive C) (hI : Function.Involutive I)
    (hfree : ∀ x, C x ≠ x) [Fintype (Leaf I)] (a : Leaf I) :
    (componentLeaves C I a).card = 2 :=
  LeafCountCore.component_leaf_count edgeLowerBound C I hC hI hfree a

theorem uniqueOther_of_involutions {X : Type u} [Fintype X]
    (C I : X → X) (hC : Function.Involutive C) (hI : Function.Involutive I)
    (hfree : ∀ x, C x ≠ x) :
    UniqueOther C I :=
  LeafCountCore.uniqueOther_of_involutions edgeLowerBound C I hC hI hfree


/-- The two geometric involutions and the congruence reversal bit
supply the entire leaf-pairing interface; both unique-other premises
are discharged by the finite component theorem. -/
theorem pairing_data_of_involutions {X : Type u} [Fintype X]
    (C I : X → X) (revC : X → Bool)
    (hC : Function.Involutive C) (hI : Function.Involutive I)
    (hfree : ∀ x, C x ≠ x) (hr : ∀ a, revC (C a) = revC a) :
    ∃ p : Leaf I → Leaf I, ∃ rev : Leaf I → Bool,
      (∀ a, p a ≠ a) ∧ Function.Involutive p ∧
      (∀ a, rev (p a) = rev a) ∧
      (∀ a, Reach C I a.val (p a).val) ∧
      (∀ a b, Reach (LeafSlotPairing.lift C revC)
        (LeafSlotPairing.lift I (LeafSlotPairing.exactReverse I)) (a.val,b)
        ((p a).val,Bool.xor b (rev a))) := by
  have hsfree (d : X × Bool) : LeafSlotPairing.lift C revC d ≠ d := by
    intro h
    exact hfree d.1 (congrArg Prod.fst h)
  have hs := uniqueOther_of_involutions
    (LeafSlotPairing.lift C revC)
    (LeafSlotPairing.lift I (LeafSlotPairing.exactReverse I))
    (LeafSlotPairing.lift_involutive C revC hC hr)
    (LeafSlotPairing.lift_involutive I (LeafSlotPairing.exactReverse I) hI
      (LeafSlotPairing.exactReverse_invariant I hI)) hsfree
  exact LeafSlotPairing.pairing_data_canonical C I revC
    (uniqueOther_of_involutions C I hC hI hfree) hs hC hI hr

end PolygonDissection.LeafComponentCount
end

section
-- Source: PolygonDissection/LocalSectors.lean
-- Modified for Lean 4.32.2 by the RegularJordan port; upstream 757b4a18, Apache-2.0.
-- import hoisted: import PolygonDissection.LocalPolygonGeometry
-- import hoisted: import Mathlib.Topology.Connected.Clopen
-- import hoisted: import Mathlib.Tactic.Linarith

open Set
namespace PolygonDissection.LocalSectors

def box (r : ℝ) : Set (ℝ × ℝ) := Ioo (-r) r ×ˢ Ioo (-r) r
def inner (r : ℝ) : Set (ℝ × ℝ) := Ioo 0 r ×ˢ Ioo 0 r
def outer (r : ℝ) : Set (ℝ × ℝ) :=
  (Ioo (-r) 0 ×ˢ Ioo (-r) r) ∪ (Ioo (-r) r ×ˢ Ioo (-r) 0)
def rays : Set (ℝ × ℝ) := {p | (p.1 = 0 ∧ 0 ≤ p.2) ∨ (p.2 = 0 ∧ 0 ≤ p.1)}

theorem inner_preconnected (r : ℝ) : IsPreconnected (inner r) :=
  ((convex_Ioo (𝕜 := ℝ) 0 r).prod (convex_Ioo 0 r)).isPreconnected

theorem outer_preconnected {r : ℝ} (hr : 0 < r) : IsPreconnected (outer r) := by
  apply IsPreconnected.union (-r/2, -r/2)
  · constructor <;> constructor <;> dsimp <;> linarith
  · constructor <;> constructor <;> dsimp <;> linarith
  · exact ((convex_Ioo (𝕜 := ℝ) (-r) 0).prod (convex_Ioo (-r) r)).isPreconnected
  · exact ((convex_Ioo (𝕜 := ℝ) (-r) r).prod (convex_Ioo (-r) 0)).isPreconnected

theorem inner_nonempty {r : ℝ} (hr : 0 < r) : (inner r).Nonempty := by
  refine ⟨(r/2,r/2), ?_⟩
  constructor <;> constructor <;> dsimp <;> linarith

theorem outer_nonempty {r : ℝ} (hr : 0 < r) : (outer r).Nonempty := by
  refine ⟨(-r/2,-r/2), Or.inl ?_⟩
  constructor <;> constructor <;> dsimp <;> linarith

theorem sides_partition (r : ℝ) :
    box r \ rays = inner r ∪ outer r := by
  ext p
  simp only [box, inner, outer, rays, mem_diff, mem_prod, mem_Ioo, mem_setOf_eq, mem_union]
  constructor
  · rintro ⟨⟨⟨hx0,hx1⟩,⟨hy0,hy1⟩⟩, hn⟩
    by_cases hx : p.1 < 0
    · exact Or.inr (Or.inl ⟨⟨hx0,hx⟩,⟨hy0,hy1⟩⟩)
    by_cases hy : p.2 < 0
    · exact Or.inr (Or.inr ⟨⟨hx0,hx1⟩,⟨hy0,hy⟩⟩)
    have hxpos : 0 < p.1 := by
      have hne : p.1 ≠ 0 := fun h => hn (Or.inl ⟨h, le_of_not_gt hy⟩)
      exact lt_of_le_of_ne (le_of_not_gt hx) (Ne.symm hne)
    have hypos : 0 < p.2 := by
      have hne : p.2 ≠ 0 := fun h => hn (Or.inr ⟨h, le_of_lt hxpos⟩)
      exact lt_of_le_of_ne (le_of_not_gt hy) (Ne.symm hne)
    exact Or.inl ⟨⟨hxpos,hx1⟩,⟨hypos,hy1⟩⟩
  · rintro (⟨⟨hx0,hx1⟩,⟨hy0,hy1⟩⟩ | ⟨⟨hx0,hx1⟩,⟨hy0,hy1⟩⟩ | ⟨⟨hx0,hx1⟩,⟨hy0,hy1⟩⟩)
    all_goals constructor
    all_goals first | (constructor <;> constructor <;> linarith) | (rintro (h | h) <;> rcases h with ⟨h,h'⟩ <;> linarith)

theorem sides_disjoint (r : ℝ) : Disjoint (inner r) (outer r) := by
  apply Set.disjoint_left.mpr
  rintro p ⟨⟨hx,_⟩,⟨hy,_⟩⟩ (h | h)
  · exact (not_lt_of_ge (le_of_lt hx)) h.1.2
  · exact (not_lt_of_ge (le_of_lt hy)) h.2.2

theorem rays_in_inner_closure {r : ℝ} (hr : 0 < r) :
    box r ∩ rays ⊆ closure (inner r) := by
  rw [inner, closure_prod_eq, closure_Ioo (ne_of_lt hr)]
  rintro p ⟨⟨⟨hx0,hx1⟩,⟨hy0,hy1⟩⟩, (⟨hx,hy⟩ | ⟨hy,hx⟩)⟩
  all_goals constructor <;> constructor <;> (try dsimp at *) <;> linarith

theorem rays_in_outer_closure {r : ℝ} (hr : 0 < r) :
    box r ∩ rays ⊆ closure (outer r) := by
  rw [outer, closure_union, closure_prod_eq, closure_prod_eq,
    closure_Ioo (show -r ≠ 0 by linarith), closure_Ioo (show -r ≠ r by linarith)]
  rintro p ⟨⟨⟨hx0,hx1⟩,⟨hy0,hy1⟩⟩, (⟨hx,hy⟩ | ⟨hy,hx⟩)⟩
  · left
    constructor <;> constructor <;> (try dsimp at *) <;> linarith
  · right
    constructor <;> constructor <;> (try dsimp at *) <;> linarith

/-- The full local-side interface is constructed from the geometric boundary
identity in normalized independent-ray coordinates. -/
theorem local_sides_of_normalized_boundary (P : Set (ℝ × ℝ))
    {r : ℝ} (hr : 0 < r) (hchart : box r ∩ frontier P = box r ∩ rays) :
    ∃ U A B : Set (ℝ × ℝ), IsOpen U ∧ (0,0) ∈ U ∧
      IsPreconnected A ∧ IsPreconnected B ∧ U \ frontier P = A ∪ B ∧
      U ∩ frontier P ⊆ closure A ∧ U ∩ frontier P ⊆ closure B := by
  refine ⟨box r,inner r,outer r,isOpen_Ioo.prod isOpen_Ioo,?_,
    inner_preconnected r,outer_preconnected hr,?_,?_,?_⟩
  · constructor <;> constructor <;> dsimp <;> linarith
  · rw [← sides_partition]
    ext p
    have hp : (p ∈ box r ∧ p ∈ frontier P) ↔ (p ∈ box r ∧ p ∈ rays) :=
      Set.ext_iff.mp hchart p
    simp only [mem_diff]
    tauto
  · rw [hchart]
    exact rays_in_inner_closure hr
  · rw [hchart]
    exact rays_in_outer_closure hr

end PolygonDissection.LocalSectors

#print axioms PolygonDissection.LocalSectors.inner_preconnected

#print axioms PolygonDissection.LocalSectors.outer_preconnected

#print axioms PolygonDissection.LocalSectors.inner_nonempty

#print axioms PolygonDissection.LocalSectors.outer_nonempty

#print axioms PolygonDissection.LocalSectors.sides_partition

#print axioms PolygonDissection.LocalSectors.sides_disjoint

#print axioms PolygonDissection.LocalSectors.rays_in_inner_closure

#print axioms PolygonDissection.LocalSectors.rays_in_outer_closure

#print axioms PolygonDissection.LocalSectors.local_sides_of_normalized_boundary
end

section
-- Source: PolygonDissection/ProblemNormalizationTransport.lean
-- import hoisted: import PolygonDissection.ProblemNormalization

/-! Gnorm transport draft. No finite certificates or local geometry dependencies.
The proofs below require target build and axiom audit. -/
namespace PolygonDissection.ProblemNormalization
open ProblemStatement Set
noncomputable section

theorem mix_eq_smul (a b : Plane) (t : ℝ) :
    mix a b t = (1-t) • a + t • b := by
  rfl

theorem scaleLaw_continuous (f : Plane → Plane) (k : ℝ)
    (hf : ScaleLaw f k) : Continuous f := by
  have h : ∀ x : Plane, f x =
      mix (mix (f (0,0)) (f (0,1)) (2*x.2))
        (mix (f (0,0)) (f (1,0)) (2*x.1)) (1/2) := by
    intro x
    have hx : mix (mix (0,0) (0,1) (2*x.2))
        (mix (0,0) (1,0) (2*x.1)) (1/2) = x := by
      apply Prod.ext <;> dsimp [mix] <;> ring
    rw [← preserves_mix f k hf, ← preserves_mix f k hf,
      ← preserves_mix f k hf, hx]
  have he : f = fun x => mix (mix (f (0,0)) (f (0,1)) (2*x.2))
        (mix (f (0,0)) (f (1,0)) (2*x.1)) (1/2) := funext h
  rw [he]
  unfold mix
  fun_prop

def scaleHomeomorph (f : Plane ≃ Plane) (k : ℝ) (hk : k ≠ 0)
    (hf : ScaleLaw f k) : Plane ≃ₜ Plane where
  toEquiv := f
  continuous_toFun := scaleLaw_continuous f k hf
  continuous_invFun := scaleLaw_continuous f.symm k⁻¹ (scaleLaw_symm f k hk hf)

theorem image_segment_of_scaleLaw (f : Plane → Plane) (k : ℝ)
    (hf : ScaleLaw f k) (a b : Plane) :
    f '' segment ℝ a b = segment ℝ (f a) (f b) := by
  rw [segment_eq_image, segment_eq_image, image_image]
  apply congrArg (fun g : ℝ → Plane => g '' Icc (0 : ℝ) 1)
  funext t
  simpa only [Function.comp_apply, ← mix_eq_smul] using preserves_mix f k hf a b t

theorem simplePolygon_image (f : Plane ≃ Plane) (k : ℝ) (hk : k ≠ 0)
    (hf : ScaleLaw f k) {P : Set Plane} (hP : SimplePolygon P) :
    SimplePolygon (f '' P) := by
  let H := scaleHomeomorph f k hk hf
  obtain ⟨hc,hi,n,hn,v,hv,hfr,he⟩ := hP
  refine ⟨hc.image H.continuous, ?_, n, hn, f ∘ v, f.injective.comp hv, ?_, ?_⟩
  · change (interior (H '' P)).Nonempty
    rw [← H.image_interior]
    exact hi.image H
  · change frontier (H '' P) = _
    rw [← H.image_frontier, hfr, image_iUnion]
    apply congrArg (fun A : Fin n → Set Plane => ⋃ i, A i)
    funext i
    change f '' segment ℝ (v i) (v (next i)) =
      segment ℝ (f (v i)) (f (v (next i)))
    exact image_segment_of_scaleLaw f k hf _ _
  · intro i j hij x hx
    obtain ⟨y,rfl⟩ := f.surjective x
    have hmem : y ∈ edge v i ∩ edge v j := by
      have h₁ := image_segment_of_scaleLaw f k hf (v i) (v (next i))
      have h₂ := image_segment_of_scaleLaw f k hf (v j) (v (next j))
      change f y ∈ segment ℝ (f (v i)) (f (v (next i))) ∩
        segment ℝ (f (v j)) (f (v (next j))) at hx
      rw [← h₁, ← h₂] at hx
      exact ⟨f.injective.mem_set_image.mp hx.1, f.injective.mem_set_image.mp hx.2⟩
    obtain ⟨h₁,h₂⟩ := he i j hij y hmem
    exact ⟨h₁.imp (congrArg f) (congrArg f), h₂.imp (congrArg f) (congrArg f)⟩

theorem dissection_transport (L R : Plane ≃ Plane) (k : ℝ) (hk : k ≠ 0)
    (hL : ScaleLaw L k) (hR : ScaleLaw R k) {P Q : Set Plane} {n : ℕ}
    (h : CommonDissection SimplePolygon P Q n) :
    CommonDissection SimplePolygon (L '' P) (R '' Q) n := by
  obtain ⟨pieces,g,hkind,hP,hQ,hdisP,hdisQ⟩ := h
  let LH := scaleHomeomorph L k hk hL
  let RH := scaleHomeomorph R k hk hR
  have hpiece : ∀ i, (transportMotion L R k hk hL hR (g i)).toEquiv ''
      (L '' pieces i) = R '' ((g i).toEquiv '' pieces i) := by
    intro i
    ext z
    constructor
    · rintro ⟨_,⟨x,hx,rfl⟩,rfl⟩
      exact ⟨(g i).toEquiv x, ⟨x,hx,rfl⟩, by simp [transportMotion]⟩
    · rintro ⟨_,⟨x,hx,rfl⟩,rfl⟩
      exact ⟨L x,⟨x,hx,rfl⟩,by simp [transportMotion]⟩
  refine ⟨fun i => L '' pieces i, fun i => transportMotion L R k hk hL hR (g i),
    fun i => simplePolygon_image L k hk hL (hkind i), ?_, ?_, ?_, ?_⟩
  · rw [← hP, image_iUnion]
  · simp_rw [hpiece]
    rw [← hQ, image_iUnion]
  · intro i j hij
    change Disjoint (interior (LH '' pieces i)) (interior (LH '' pieces j))
    rw [← LH.image_interior, ← LH.image_interior]
    exact Set.disjoint_left.mpr (fun z hz hz' => by
      obtain ⟨x,hx,rfl⟩ := hz
      exact Set.disjoint_left.mp (hdisP hij) hx (LH.injective.mem_set_image.mp hz'))
  · intro i j hij
    rw [hpiece, hpiece]
    change Disjoint (interior (RH '' ((g i).toEquiv '' pieces i)))
      (interior (RH '' ((g j).toEquiv '' pieces j)))
    rw [← RH.image_interior, ← RH.image_interior]
    exact Set.disjoint_left.mpr (fun z hz hz' => by
      obtain ⟨x,hx,rfl⟩ := hz
      exact Set.disjoint_left.mp (hdisQ hij) hx (RH.injective.mem_set_image.mp hz'))

end
end PolygonDissection.ProblemNormalization
end

section
-- Source: PolygonDissection/Research/LeafTransport/CornerTree.lean
-- Modified for Lean 4.32.2 by the RegularJordan port; upstream 757b4a18, Apache-2.0.
-- import hoisted: import PolygonDissection.LeafVDComponentBase
-- import hoisted: import Mathlib.Combinatorics.SimpleGraph.Acyclic
-- import hoisted: import Mathlib.Data.Fintype.Sum

/-! # Nonbacktracking walks in a subdivided corner multigraph

An edge occurrence becomes a vertex, so a walk remembers the owner even
when another edge has precisely the same two ends. -/
namespace PolygonDissection.Research.LeafTransport
open SimpleGraph
namespace CornerTree

variable {V E : Type*} (u v : E → V)

/-- Incidence subdivision, retaining both the original vertices and the edge identities. -/
def subdivision : SimpleGraph (V ⊕ E) where
  Adj
    | .inl x, .inr e | .inr e, .inl x => x = u e ∨ x = v e
    | _, _ => False
  symm := ⟨by rintro (x|e) (y|f) h <;> exact h⟩
  loopless := ⟨by rintro (x|e) <;> exact id⟩

private def halfEdge (b : E × Bool) : (subdivision u v).edgeSet :=
  ⟨s(Sum.inl (if b.2 then v b.1 else u b.1), Sum.inr b.1), by
    change (_ = _ ∨ _ = _)
    cases b with | mk e dir => cases dir <;> simp⟩

private theorem halfEdge_surjective : Function.Surjective (halfEdge u v) := by
  rintro ⟨z,hz⟩
  induction z using Sym2.inductionOn with
  | _ x y =>
    cases x with
    | inl x =>
      cases y with
      | inl y => exact False.elim hz
      | inr e =>
        rcases hz with h|h <;> subst x
        · exact ⟨(e,false),rfl⟩
        · exact ⟨(e,true),rfl⟩
    | inr e =>
      cases y with
      | inr f => exact False.elim hz
      | inl x =>
        rcases hz with h|h <;> subst x
        · exact ⟨(e,false),Subtype.ext (Sym2.eq_swap)⟩
        · exact ⟨(e,true),Subtype.ext (Sym2.eq_swap)⟩

private theorem subdivision_connected (r : V)
    (hc : ∀ x, LeafVDComponent.Connected u v r x) : (subdivision u v).Connected := by
  let G := subdivision u v
  have liftReach (x : V) : G.Reachable (.inl r) (.inl x) := by
    induction hc x with
    | refl => exact .rfl
    | @tail a b _ hab ih =>
      obtain ⟨e,⟨heu,hev⟩|⟨heu,hev⟩⟩ := hab
      · exact ih.trans ((show G.Adj (.inl a) (.inr e) from Or.inl heu.symm).reachable.trans
          (show G.Adj (.inr e) (.inl b) from Or.inr hev.symm).reachable)
      · exact ih.trans ((show G.Adj (.inl a) (.inr e) from Or.inr hev.symm).reachable.trans
          (show G.Adj (.inr e) (.inl b) from Or.inl heu.symm).reachable)
  apply (connected_iff_exists_forall_reachable G).mpr
  refine ⟨.inl r, ?_⟩
  rintro (x|e)
  · exact liftReach x
  · exact (liftReach (u e)).trans
      (show G.Adj (.inl (u e)) (.inr e) from Or.inl rfl).reachable

/-- An upper bound by twice the number of occurrences suffices: connectedness
supplies the other inequality. No no-loop or no-parallel-edge premise is needed. -/
theorem isTree [Finite V] [Finite E] (r : V)
    (hc : ∀ x, LeafVDComponent.Connected u v r x)
    (ht : Nat.card E + 1 = Nat.card V) : (subdivision u v).IsTree := by
  classical
  letI := Fintype.ofFinite V
  letI := Fintype.ofFinite E
  have hconn := subdivision_connected u v r hc
  have low := hconn.card_vert_le_card_edgeSet_add_one
  have high := Nat.card_le_card_of_surjective _ (halfEdge_surjective u v)
  rw [Nat.card_prod, show Nat.card Bool = 2 by simp [Nat.card_eq_fintype_card]] at high
  rw [Nat.card_sum] at low
  apply isTree_iff_connected_and_card.mpr
  refine ⟨hconn, ?_⟩
  rw [Nat.card_sum]
  omega

variable {W : Type*} {G : SimpleGraph W}

/-- Each two consecutive steps have distinct outside vertices. The final
length constraint prevents the clamped indexing of `getVert` from counting a
fictitious step. -/
def Nonbacktracking {a b : W} (p : G.Walk a b) : Prop :=
  ∀ i, i + 2 ≤ p.length → p.getVert i ≠ p.getVert (i+2)

/-- In a forest local non-reversal already forces a path, even for infinite forests. -/
theorem isPath_of_nonbacktracking (hg : G.IsAcyclic) {a b : W} (p : G.Walk a b)
    (hn : Nonbacktracking p) : p.IsPath := by
  classical
  induction p with
  | nil => exact .nil
  | @cons x y z h q ih =>
    have hq : q.IsPath := ih fun i hi => by
      simpa only [Walk.getVert_cons_succ, Nat.succ_add] using
        hn (i+1) (by rw [Walk.length_cons]; omega)
    apply (Walk.cons_isPath_iff h q).mpr
    refine ⟨hq, fun hx => ?_⟩
    let s := q.takeUntil x hx
    have he := hg.path_unique (⟨s,hq.takeUntil hx⟩ : G.Path y x) (.singleton h.symm)
    have hw : s = .cons h.symm .nil := congrArg Subtype.val he
    have ht := q.take_spec hx
    change s.append _ = q at ht
    rw [hw] at ht
    rw [← ht] at hn
    exact hn 0 (by simp [Walk.append]) (by simp [Walk.append])

/-- Two nonbacktracking blocks glue if the last incoming occurrence
and the first outgoing occurrence differ. In a subdivision these are the
neighbours on the two sides of the join, so parallel edges remain visible. -/
theorem nonbacktracking_append {a b c : W} (p : G.Walk a b) (q : G.Walk b c)
    (hp : Nonbacktracking p) (hq : Nonbacktracking q)
    (hj : 0 < p.length → 0 < q.length → p.getVert (p.length-1) ≠ q.getVert 1) :
    Nonbacktracking (p.append q) := by
  intro i hi
  rw [Walk.length_append] at hi
  simp only [Walk.getVert_append]
  by_cases left : i+2 < p.length
  · simpa only [if_pos left, if_pos (show i < p.length by omega)] using hp i (by omega)
  by_cases mid : i+2 = p.length
  · simp only [if_pos (show i < p.length by omega), if_neg left, mid, Nat.sub_self,
      Walk.getVert_zero]
    simpa only [ite_self, mid, Walk.getVert_length] using hp i (by omega)
  by_cases last : i < p.length
  · simp only [if_pos last, if_neg left, show i+2-p.length = 1 by omega]
    rw [show i = p.length-1 by omega]
    exact hj (by omega) (by omega)
  · simp only [if_neg last, if_neg left]
    rw [show i+2-p.length = i-p.length+2 by omega]
    exact hq _ (by omega)

/-- Rank zero in the existing component model determines every intermediate
vertex and edge occurrence of any nonbacktracking walk between two points. -/
theorem component_walk_unique [Finite V] [Finite E] (r : V)
    (ht : LeafVDComponent.rank u v r = 0)
    {a b : LeafVDComponent.CV u v r ⊕ LeafVDComponent.CE u v r}
    (p q : (subdivision (LeafVDComponent.src u v r) (LeafVDComponent.dst u v r)).Walk a b)
    (hp : Nonbacktracking p) (hq : Nonbacktracking q) : p = q := by
  classical
  letI := Fintype.ofFinite (LeafVDComponent.CV u v r)
  letI := Fintype.ofFinite (LeafVDComponent.CE u v r)
  have hc := (LeafVDComponent.rank_zero_iff u v r).mp ht
  have tree := isTree _ _ (LeafVDComponent.base u v r)
    (LeafVDComponent.connected u v r) (by simpa only [Nat.card_eq_fintype_card] using hc)
  exact congrArg Subtype.val (tree.IsAcyclic.path_unique
    ⟨p,isPath_of_nonbacktracking tree.IsAcyclic p hp⟩
    ⟨q,isPath_of_nonbacktracking tree.IsAcyclic q hq⟩)

end CornerTree
end PolygonDissection.Research.LeafTransport
end

section
-- Source: PolygonDissection/Research/LeafTransport/Itinerary.lean
-- import hoisted: import PolygonDissection.Research.LeafTransport.AlternatingLeaf
-- import hoisted: import PolygonDissection.LeafCountCore

/-! # First-hit itineraries and elimination of paired flags

For either stage (C/I or M/J), the state is a *flag occurrence*.
The index supplies the colour even if both involutions have the same image. -/
namespace PolygonDissection.Research.LeafTransport

open AlternatingLeaf LeafPairTransport

variable {X : Type*} (C I : X → X)

theorem reach_alt (a : X) (n : ℕ) : Reach C I a (alt C I a n) := by
  induction n with
  | zero => exact .refl
  | succ n ih =>
    apply ih.tail
    rw [alt_succ]
    unfold stepAt
    split <;> simp [Step]

theorem cross_step (M J : X → X) (a : X) (n : ℕ) : alt M J a (2*n+1) = M (alt M J a (2*n)) := by
  simp [alt, Nat.mul_mod_right]

theorem join_step (M J : X → X) (a : X) (n : ℕ) : alt M J a (2*(n+1)) = J (alt M J a (2*n+1)) := by
  rw [show 2*(n+1) = (2*n+1)+1 by omega]
  simp [alt, Nat.add_mod]

section
variable [Finite X] (hC : Function.Involutive C) (hI : Function.Involutive I)
    (hfree : ∀ x, C x ≠ x)

include hC hI hfree in
/-- Construct the old existential interface from the first-hit proof. -/
theorem uniqueOther : UniqueOther C I := by
  intro a
  let m := hit C I hC hI a.val a.property
  let b : Leaf I := ⟨alt C I a.val m, (hit_spec C I hC hI _ _).2⟩
  refine ⟨b, ⟨fun h => hit_ne C I hC hfree hI _ _ (congrArg Subtype.val h),
    reach_alt C I _ _⟩, ?_⟩
  intro d hd
  exact Subtype.ext (unique_other C I hC hI _ _ d.property hd.2
    (fun h => hd.1 (Subtype.ext h)))

/-- Any previously constructed partner is the last actual flag. -/
theorem partner_eq_hit (h : UniqueOther C I) (a : Leaf I) :
    (partner C I h a).val = alt C I a.val (hit C I hC hI a.val a.property) := by
  obtain ⟨hne,hr⟩ := partner_spec C I h a
  exact unique_other C I hC hI _ _ (partner C I h a).property hr (fun e => hne (Subtype.ext e))

/-- A reachable flag occurs in the bounded itinerary, in either stage. -/
theorem reach_iff_index (a : Leaf I) (b : X) :
    Reach C I a.val b ↔ ∃ k ≤ hit C I hC hI a.val a.property, alt C I a.val k = b :=
  ⟨reach_mem C I hC hI _ _, fun ⟨k,_,h⟩ => h ▸ reach_alt C I _ k⟩

omit [Finite X] in
include hC hI in
/-- Reversing a first-hit itinerary recovers each prefix state in reverse order. -/
theorem reverse_alt (a : X) {m : ℕ} (hm : m % 2 = 1) (k : ℕ) (hk : k ≤ m) :
    alt C I (alt C I a m) k = alt C I a (m-k) := by
  induction k with
  | zero => simp [alt]
  | succ k ih =>
    rw [alt_succ, ih (by omega)]
    let j := m-(k+1)
    have hj : m-k = j+1 := by dsimp [j]; omega
    have hp : stepAt C I k = stepAt C I j := by
      unfold stepAt
      rw [show k % 2 = j % 2 by dsimp [j]; omega]
    rw [hj, alt_succ, hp, stepAt_involutive C I hC hI]

/-- One index per open M/J component. The order on keys only chooses its direction.
A geometric identification of corner flags as two per corner gives the count. -/
theorem open_component_count {K : Type*} [Finite K] (corners : Leaf I ≃ K × Bool)
    (key : Leaf I → ℕ) (hk : Function.Injective key) :
    Nat.card (LeafCountCore.Rep key (partner C I (uniqueOther C I hC hI hfree))) =
      Nat.card K := by
  let p := partner C I (uniqueOther C I hC hI hfree)
  have np (a : Leaf I) : p a ≠ a := (partner_spec C I _ a).1
  let e : LeafCountCore.Moved p ≃ Leaf I :=
    ⟨Subtype.val, fun a => ⟨a, np a⟩, fun _ => rfl, fun _ => rfl⟩
  have hc := LeafCountCore.card_moved key hk p (partner_involutive C I hC hI _)
  rw [Nat.card_congr e, Nat.card_congr corners, Nat.card_prod, show Nat.card Bool = 2 by simp [Nat.card_eq_fintype_card]] at hc
  change Nat.card (LeafCountCore.Rep key p) = _
  omega

end
end PolygonDissection.Research.LeafTransport
end

section
-- Source: PolygonDissection/Research/RowGraph/Alternating.lean
-- import hoisted: import PolygonDissection.Research.RowGraph.Banks
-- import hoisted: import PolygonDissection.Research.RowGraph.Matching
-- import hoisted: import PolygonDissection.Research.RowGraph.PairPeriod

/-! # Orienting alternating circuits, also with reflections

Each of two perfect matchings reverses a common Boolean colouring.
An orientation belongs to a circuit. There is no preferred direction
on a transported interval or on the ambient polygon.
-/
namespace PolygonDissection.Research.RowGraph
open Equiv Equiv.Perm LeafPairTransport
open scoped Classical BigOperators
noncomputable section


variable {X : Type*}

/-- A finite system of transported ports and local links.
At cuts the local link fixes the port. The across-row matching
of these ports is provided separately by `bridge`. -/
structure Cut (X : Type*) where
  move : X → X
  link : X → X
  move_inv : Function.Involutive move
  link_inv : Function.Involutive link
  move_free : ∀ x, move x ≠ x
  bridge : Leaf link → Leaf link
  bridge_inv : Function.Involutive bridge
  bridge_free : ∀ x, bridge x ≠ x

namespace Cut
variable (D : Cut X)

def related : Setoid X where
  r := Reach D.move D.link
  iseqv := ⟨fun _ => .refl,fun h => reach_symmetric _ _ D.move_inv D.link_inv h,
    fun h k => Relation.ReflTransGen.trans h k⟩

abbrev Class := Quotient D.related
def cls : X → D.Class := Quotient.mk _

theorem cls_eq (x y : X) :
    D.cls x = D.cls y ↔ Reach D.move D.link x y := Quotient.eq

theorem cls_onto : Function.Surjective D.cls := Quotient.mk_surjective

@[simp] theorem cls_move (x) : D.cls (D.move x) = D.cls x :=
  Eq.symm ((D.cls_eq _ _).mpr (.single (.inl rfl)))
@[simp] theorem cls_link (x) : D.cls (D.link x) = D.cls x :=
  Eq.symm ((D.cls_eq _ _).mpr (.single (.inr rfl)))

variable [Finite X]

theorem two : UniqueOther D.move D.link :=
  PairPeriod.finite _ _ D.move_inv D.link_inv D.move_free

def other := partner D.move D.link D.two

theorem other_inv : Function.Involutive D.other :=
  partner_involutive _ _ D.move_inv D.link_inv D.two

theorem other_ne (x : Leaf D.link) : D.other x ≠ x := (partner_spec _ _ D.two x).1

theorem cls_other (x : Leaf D.link) : D.cls (D.other x).val = D.cls x.val :=
  ((D.cls_eq _ _).mpr (partner_spec _ _ D.two x).2).symm

theorem leaf_class (x y : Leaf D.link) : D.cls x.val = D.cls y.val ↔ y = x ∨ y = D.other x := by
  refine ⟨fun e => or_iff_not_imp_left.mpr (fun ne =>
    (partner_eq _ _ D.two x y ne ((D.cls_eq _ _).mp e)).symm),?_⟩
  rintro (rfl|rfl)
  · rfl
  exact (D.cls_other x).symm

def incoming := Classical.choose
  (alternating_coloring D.bridge D.other D.bridge_inv D.other_inv D.bridge_free D.other_ne)

@[simp] theorem incoming_bridge (a : Leaf D.link) : D.incoming (D.bridge a) = !D.incoming a :=
  (Classical.choose_spec (alternating_coloring D.bridge D.other
    D.bridge_inv D.other_inv D.bridge_free D.other_ne)).1 a

@[simp] theorem incoming_other (a : Leaf D.link) : D.incoming (D.other a) = !D.incoming a :=
  (Classical.choose_spec (alternating_coloring D.bridge D.other
    D.bridge_inv D.other_inv D.bridge_free D.other_ne)).2 a

abbrev Arc := {a : Leaf D.link // D.incoming a = true}

def arrive : D.Arc ↪ D.Class where
  toFun a := D.cls a.val.val
  inj' a b eq := by
    rcases (D.leaf_class _ _).mp eq with e|e
    · exact Subtype.ext e.symm
    have h := b.property
    rw [e,D.incoming_other,a.property] at h
    contradiction

def successor : Perm D.Arc where
  toFun a := ⟨D.other (D.bridge a.val),by rw [incoming_other,incoming_bridge,Bool.not_not,a.property]⟩
  invFun a := ⟨D.bridge (D.other a.val),by rw [incoming_bridge,incoming_other,Bool.not_not,a.property]⟩
  left_inv a := Subtype.ext (by dsimp only; rw [D.other_inv _,D.bridge_inv _])
  right_inv a := Subtype.ext (by dsimp only; rw [D.bridge_inv _,D.other_inv _])

theorem arrive_succ (a : D.Arc) : D.arrive (D.successor a) = D.cls (D.bridge a.val).val :=
  D.cls_other _

theorem arc_exists (d : Leaf D.link) :
    ∃ a : D.Arc, a.val = d ∨ D.bridge a.val = d := by
  cases h : D.incoming d
  · exact ⟨⟨D.bridge d,by rw [D.incoming_bridge,h]; rfl⟩,.inr (D.bridge_inv d)⟩
  exact ⟨⟨d,h⟩,.inl rfl⟩

abbrev Closed := {c : D.Class // c ∉ Set.range D.arrive}

def names : D.Arc ⊕ D.Closed ≃ D.Class :=
  (Equiv.sumCongr (Equiv.ofInjective D.arrive D.arrive.injective) (Equiv.refl _)).trans
    (Equiv.Set.sumCompl _)

def name (x : X) := D.names.symm (D.cls x)

theorem name_eq (x y : X) : D.name x = D.name y ↔ Reach D.move D.link x y :=
  D.names.symm.injective.eq_iff.trans (D.cls_eq _ _)

theorem name_onto : Function.Surjective D.name := D.names.symm.surjective.comp D.cls_onto

theorem name_arrive (a : D.Arc) : D.name a.val.val = .inl a := D.names.symm_apply_apply (.inl a)

theorem name_depart (a : D.Arc) : D.name (D.bridge a.val).val = .inl (D.successor a) :=
  D.names.symm_apply_eq.mpr (D.arrive_succ a).symm

end Cut

end
end PolygonDissection.Research.RowGraph
end

section
-- Source: PolygonDissection/Research/RowGraph/PairInvariant.lean
-- import hoisted: import PolygonDissection.Research.RowGraph.PairPeriod

/-! # A two-state invariant at the ends of an alternating path -/
namespace PolygonDissection.Research.RowGraph
open LeafPairTransport Function
open scoped Classical
noncomputable section

/-- The second involution need only respect the invariant away
from its fixed points. Those are precisely the ends at which the
comparison changes the state. -/
theorem PairPeriod.transport {X Y : Type*} {C I : X → X}
    (c : Function.Involutive C) (i : Function.Involutive I)
    (R : Y → Y → Prop) (refl : Reflexive R) (tr : Transitive R)
    (v : X → Bool → Y) (hc : ∀ d b, R (v d b) (v (C d) (!b)))
    (hi : ∀ d b, I d ≠ d → R (v d b) (v (I d) (!b)))
    {a z : Leaf I} (ne : z ≠ a) (path : Reach C I a.val z.val) (b : Bool) : R (v a.val b) (v z.val (!b)) := by
  obtain ⟨m,pos,per,e⟩ := PairPeriod.half C I c i _ _ ne path
  have across (n : ℕ) (hn : n < m) : R (v a.val b) (v ((I ∘ C)^[n] a.val) b) := by
    induction n with
    | zero => exact refl _
    | succ n ih =>
      have moving : I ((I ∘ C)^[n+1] a.val) ≠ (I ∘ C)^[n+1] a.val := by
        intro h
        have p := (PairPeriod.fixed C I c i a (n+1)).mp h
        have := p.minimalPeriod_le (by omega)
        omega
      rw [iterate_succ_apply',comp_apply] at moving ⊢
      have h := tr (ih (by omega)) (hc _ b)
      simpa only [Bool.not_not] using tr h (hi _ (!b) (mt (congrArg I) moving))
  obtain _|n := m
  · contradiction
  rw [iterate_succ_apply',comp_apply] at e
  rw [← i.injective (e.trans z.property.symm)]
  exact tr (across n (by omega)) (hc _ _)

/-- Reading the actual partner is one application to the two leaves. -/
theorem partner_invariant {X Y : Type*} {C I : X → X}
    (c : Function.Involutive C) (i : Function.Involutive I)
    (two : UniqueOther C I) (R : Y → Y → Prop) (refl : Reflexive R) (tr : Transitive R)
    (v : X → Bool → Y) (hc : ∀ d b, R (v d b) (v (C d) (!b)))
    (hi : ∀ d b, I d ≠ d → R (v d b) (v (I d) (!b)))
    (a : Leaf I) (b : Bool) : R (v a.val b) (v (partner C I two a).val (!b)) := by
  obtain ⟨ne,path⟩ := partner_spec C I two a
  exact PairPeriod.transport c i R refl tr v hc hi ne path b

end
end PolygonDissection.Research.RowGraph
end

section
-- Source: PolygonDissection/Research/RowGraph/Sight.lean
-- import hoisted: import PolygonDissection.Research.RowGraph.VisualAngle
-- import hoisted: import Mathlib.Analysis.Normed.Module.Convex
-- import hoisted: import Mathlib.Topology.LocallyConstant.Basic

/-! # Separation by a polygonal chain with an exposed edge

A second use of visual-angle reciprocity. The sum of visual angles
is unchanged along any viewing segment disjoint from the trace.
It changes across a single isolated point, even if the rest of
the chain self-intersects or consists of several circuits.
-/
namespace PolygonDissection.Research.RowGraph.Secant
open DirectedAngle Finset Set Filter
open scoped Classical BigOperators Real ComplexConjugate Topology
noncomputable section
variable {a b x y : ℂ}

theorem swing_product {u v : ℂ} (h : u ≠ 0) (k : v ≠ 0) :
    swing u v = (conj u * v).arg := by
  rw [← swing_mul ((map_ne_zero (starRingEnd ℂ)).mpr h) h k,← Complex.normSq_eq_conj_mul_self]
  have e : (↑(Complex.normSq u) : ℂ).arg = 0 := Complex.arg_ofReal_of_nonneg
    (Complex.normSq_nonneg _)
  rw [swing_arg (by exact_mod_cast (Complex.normSq_pos.mpr h).ne'),e,sub_zero]
  · rw [e,sub_zero]; exact (Complex.arg_mem_Ioc _).1
  rw [e,sub_zero]; exact (Complex.arg_mem_Ioc _).2

/-- An oriented crossing breaks the reciprocity identity. -/
theorem crossing_reciprocity {a b x y : ℂ} (u : 0 < (conj (a-x)*(b-x)).im)
    (v : (conj (a-y)*(b-y)).im < 0) (w : (conj (x-a)*(y-a)).im < 0)
    (z : 0 < (conj (x-b)*(y-b)).im) :
    visual x a b - visual y a b ≠ visual a x y - visual b x y := by
  have p := mul_ne_zero_iff.mp (show conj (a-x)*(b-x) ≠ 0 by intro e; rw [e,Complex.zero_im] at u; exact lt_irrefl _ u)
  have q := mul_ne_zero_iff.mp (show conj (a-y)*(b-y) ≠ 0 by intro e; rw [e,Complex.zero_im] at v; exact lt_irrefl _ v)
  have ax : a-x ≠ 0 := by intro h; exact p.1 (by rw [h,map_zero])
  have ay : a-y ≠ 0 := by intro h; exact q.1 (by rw [h,map_zero])
  have rev {s t : ℂ} (m : s-t ≠ 0) : t-s ≠ 0 := by rwa [← neg_sub,neg_ne_zero]
  simp only [visual,swing_product ax p.2,swing_product ay q.2,swing_product (rev ax) (rev ay),
    swing_product (rev p.2) (rev q.2)]
  linarith only [Complex.arg_neg_iff.mpr v,Complex.arg_neg_iff.mpr w,
    Complex.arg_nonneg_iff.mpr u.le,Complex.arg_nonneg_iff.mpr z.le]

variable {I : Type*} [Fintype I] (σ : Equiv.Perm I) (p : I → ℂ)

def view (x : ℂ) := ∑ i, visual x (p i) (p (σ i))

def defect (x y : ℂ) (i : I) :=
  visual x (p i) (p (σ i)) - visual y (p i) (p (σ i)) -
    (visual (p i) x y - visual (p (σ i)) x y)

theorem view_change (x y : ℂ) :
    ∑ i, defect σ p x y i = view σ p x - view σ p y := by
  unfold defect view
  simp only [sum_sub_distrib,Equiv.sum_comp σ (fun a => visual (p a) x y),sub_self,sub_zero]

def trace := ⋃ i, segment ℝ (p i) (p (σ i))

theorem view_near (x : ℂ) (hx : x ∈ (trace σ p)ᶜ) :
    ∃ r > (0:ℝ), ∀ y ∈ Metric.ball x r, view σ p y = view σ p x := by
  have o : IsOpen (trace σ p)ᶜ :=
    (isClosed_iUnion_of_finite (fun i => (compact (p i) (p (σ i))).isClosed)).isOpen_compl
  obtain ⟨r,g,h⟩ := Metric.isOpen_iff.mp o x hx
  refine ⟨r,g,fun y m => sub_eq_zero.mp ?_⟩
  rw [← view_change]
  apply Finset.sum_eq_zero
  intro i _
  apply sub_eq_zero.mpr
  have subset : segment ℝ y x ⊆ Metric.ball x r := (convex_ball x r).segment_subset m
    (Metric.mem_ball_self g)
  exact reciprocity (Set.disjoint_left.mpr fun _ a b =>
    h (subset a) (mem_iUnion.mpr ⟨i,b⟩))

theorem view_constant : IsLocallyConstant (fun x : ↥((trace σ p)ᶜ) => view σ p x.val) := by
  rw [IsLocallyConstant.iff_exists_open]
  intro x
  obtain ⟨r,g,h⟩ := view_near σ p x.val x.property
  let A : Set ↥((trace σ p)ᶜ) := (fun y => y.val) ⁻¹' Metric.ball x.val r
  have m : x ∈ A := by
    change x.val ∈ Metric.ball x.val r
    exact Metric.mem_ball_self g
  exact ⟨A,Metric.isOpen_ball.preimage continuous_subtype_val,m,fun y => h y.val⟩

private theorem cut_side (x y a b : ℂ)
    (d : 0 < (conj (a-x)*(b-x)).im)
    (e : (conj (a-y)*(b-y)).im < 0) :
    x ∉ segment ℝ a b ∧ y ∉ segment ℝ a b := by
  have line {w} (h : w ∈ segment ℝ a b) : (conj (a-w)*(b-w)).im = 0 := by
    rw [segment_eq_image] at h
    obtain ⟨t,_,rfl⟩ := h
    simp
    ring
  exact ⟨fun h => d.ne' (line h),fun h => e.ne (line h)⟩

/-- Separation needs just one point in the open part of one side
not covered by another side. No injectivity or simplicity hypotheses
on the rest of the drawing are required. -/
theorem exposed (i : I) (ne : p i ≠ p (σ i)) {c : ℂ}
    (m : c ∈ openSegment ℝ (p i) (p (σ i)))
    (iso : ∀ j, j ≠ i → c ∉ segment ℝ (p j) (p (σ j))) :
    ¬ IsPreconnected (trace σ p)ᶜ := by
  intro conn
  letI := isPreconnected_iff_preconnectedSpace.mp conn
  let a := p i
  let b := p (σ i)
  let U := (⋃ j : {j // j ≠ i}, segment ℝ (p j.val) (p (σ j.val)))ᶜ
  have op : IsOpen U :=
    (isClosed_iUnion_of_finite (fun j : {j // j ≠ i} => (compact (p j.val)
      (p (σ j.val))).isClosed)).isOpen_compl
  obtain ⟨r,rp,sub⟩ := Metric.isOpen_iff.mp op c (by
    intro h
    obtain ⟨j,h⟩ := mem_iUnion.mp h
    exact iso j.val j.property h)
  let u := Complex.I * (b-a)
  have close (l : ℂ) :
      ∀ᶠ t in nhdsWithin (0:ℝ) (Set.Ioi 0), c + t • l ∈ Metric.ball c r := by
    exact (show Continuous (fun t : ℝ => c + t • l) by fun_prop).continuousWithinAt.eventually
      (Metric.isOpen_ball.eventually_mem (by simpa [Metric.mem_ball] using rp))
  obtain ⟨t,xm,ym,(tp : 0 < t)⟩ := ((close u).and ((close (-u)).and
    (self_mem_nhdsWithin : ∀ᶠ t in nhdsWithin (0:ℝ) (Set.Ioi 0), t ∈ Set.Ioi 0))).exists
  let x := c + t • u
  let y := c + t • (-u)
  have pos := mul_pos tp (Complex.normSq_pos.mpr (sub_ne_zero.mpr (Ne.symm ne)))
  have cross :
      0 < (conj (a-x)*(b-x)).im ∧ (conj (a-y)*(b-y)).im < 0 ∧
      (conj (x-a)*(y-a)).im < 0 ∧ 0 < (conj (x-b)*(y-b)).im := by
    change 0 < t * Complex.normSq (b-a) at pos
    obtain ⟨l,s,gl,gs,sum,k⟩ := m
    have K : c = (1-s) • a + s • b := by rw [show 1-s = l by linarith];exact k.symm
    have L := mul_pos (sub_pos.mpr (show s < 1 by linarith)) pos
    have R := mul_pos gs pos
    simp only [Complex.mul_im,Complex.conj_re,Complex.conj_im]
    simp [x,y,K,u,Complex.normSq_apply] at pos L R ⊢
    refine ⟨?_,?_,?_,?_⟩ <;> linarith only [pos,L,R]
  obtain ⟨dx,dy⟩ := cut_side _ _ _ _ cross.1 cross.2.1
  have off {z} (m : z ∈ Metric.ball c r) (d : z ∉ segment ℝ a b) : z ∈ (trace σ p)ᶜ := by
    intro h
    obtain ⟨j,s⟩ := mem_iUnion.mp h
    by_cases e : j = i
    · subst j
      exact d s
    exact sub m (mem_iUnion.mpr ⟨⟨j,e⟩,s⟩)
  have eq : view σ p x = view σ p y :=
    (view_constant σ p).apply_eq_of_preconnectedSpace ⟨x,off xm dx⟩ ⟨y,off ym dy⟩
  have zero := (view_change σ p x y).trans (sub_eq_zero.mpr eq)
  rw [Finset.sum_eq_single_of_mem i (mem_univ _) ?_] at zero
  · exact crossing_reciprocity cross.1 cross.2.1 cross.2.2.1 cross.2.2.2 (sub_eq_zero.mp zero)
  intro j _ h
  have path : segment ℝ x y ⊆ U := ((convex_ball c r).segment_subset xm ym).trans sub
  exact sub_eq_zero.mpr (reciprocity (disjoint_left.mpr fun _ g z =>
    path g (mem_iUnion.mpr ⟨⟨j,h⟩,z⟩)))

end
end PolygonDissection.Research.RowGraph.Secant
end

section
-- Source: PolygonDissection/Research/RowGraph/TangentTurn.lean
-- import hoisted: import PolygonDissection.Research.RowGraph.Aligned
-- import hoisted: import PolygonDissection.Research.RowGraph.VisualAngle

/-! # The theorem on turning tangents for a polygonal Jordan curve

The input is an injective vertex cycle, with distinct sides meeting
only at common endpoints. Flat vertices are welcome. We do not assume
convexity, orientation, a triangulation or a point in the interior.
-/
namespace PolygonDissection.Research.RowGraph.Secant
open DirectedAngle Equiv Finset
open scoped Classical BigOperators Real
noncomputable section

variable {X : Type*} {σ : Perm X} {p : X → ℂ}

/-- Signed change of direction at i, in radians. -/
def bend (σ : Perm X) (p : X → ℂ) (i : X) :=
  swing (p i - p (σ.symm i)) (p (σ i) - p i)

open Aligned in
theorem dir_swing {u v : ℂ} (ne : u ≠ 0) : dir v = rot (swing u v) * dir u := by
  have e := dir_turn v (-u)
  rw [dir_neg ne] at e
  rw [swing,sub_eq_add_neg,rot_add,rot_neg,rot_pi,neg_one_mul,neg_mul,← mul_neg,← e,
    ← mul_assoc,unit_cancel (rot_norm _),one_mul]

def angle (σ : Perm X) (p : X → ℂ) (i j : X) :=
  if i = j ∨ i = σ j then (0:ℝ) else visual (p i) (p j) (p (σ j))

structure Simple (σ : Perm X) (p : X → ℂ) : Prop where
  inj : Function.Injective p
  step : ∀ i, σ i ≠ i
  meet : ∀ i j, i ≠ j → ∀ z ∈ segment ℝ (p i) (p (σ i)),
    z ∈ segment ℝ (p j) (p (σ j)) →
    (z = p i ∨ z = p (σ i)) ∧ (z = p j ∨ z = p (σ j))

namespace Simple
variable (h : Simple σ p)
include h

theorem no_two (i) : σ (σ i) ≠ i := by
  intro e
  let z := (2:ℝ)⁻¹ • p i + (2:ℝ)⁻¹ • p (σ i)
  have m : z ∈ segment ℝ (p i) (p (σ i)) :=
    ⟨2⁻¹,2⁻¹,by norm_num,by norm_num,by norm_num,rfl⟩
  have u : z ∈ segment ℝ (p (σ i)) (p (σ (σ i))) := by rwa [e,segment_symm]
  have t : (2:ℝ) • z = p i + p (σ i) := by simp [z,smul_add,smul_smul]
  apply h.step i
  apply h.inj
  rcases (h.meet i (σ i) (h.step i).symm z m u).1 with a|a <;>
    rw [a,two_smul] at t <;> exact (by first | exact (add_left_cancel t).symm | exact add_right_cancel t)

theorem joint (i) :
    angle σ p i (σ i) + angle σ p (σ (σ i)) i = bend σ p (σ i) := by
  have h₁ := h.inj.ne (h.step i).symm
  have h₂ := h.inj.ne (h.step (σ i))
  have h₃ := h.inj.ne (h.no_two i)
  simp only [angle,bend,Equiv.symm_apply_apply,if_neg,not_or,ne_eq,h.step i, h.step (σ i),
    h.no_two i,(h.step i).symm,(h.no_two i).symm,or_self,↓reduceIte]
  apply junction (straight_test h₁ h₂ ?_)
  intro z a b
  obtain ⟨x,y⟩ := h.meet i (σ i) (h.step i).symm z a b
  exact x.resolve_left (fun e => h₃ (e.symm.trans (y.resolve_left
    (fun f => h₁ (e.symm.trans f)))).symm)

theorem differences (i j) :
    angle σ p i j - angle σ p (σ i) j - (if σ i = j then bend σ p j else 0) =
      angle σ p j i - angle σ p (σ j) i - (if σ j = i then bend σ p i else 0) := by
  by_cases e : i = j
  · rw [e]
  by_cases a : σ i = j
  · subst j
    rw [if_pos rfl,if_neg (h.no_two i),← h.joint]
    simp only [angle,or_true,true_or,if_true]
    ring
  by_cases b : σ j = i
  · subst i
    rw [if_pos rfl,if_neg (h.no_two j),← h.joint]
    simp only [angle,or_true,true_or,if_true]
    ring
  have dis : Disjoint (segment ℝ (p i) (p (σ i))) (segment ℝ (p j) (p (σ j))) := by
    apply Set.disjoint_left.mpr
    intro z u v
    obtain ⟨x,y⟩ := h.meet i j e z u v
    rcases x with rfl|rfl <;> rcases y with f|f <;> first
      | exact e (h.inj f)
      | exact a (h.inj f)
      | exact b (h.inj f).symm
      | exact e (σ.injective (h.inj f))
  simp only [angle,e,Ne.symm e,a,b,Ne.symm a,Ne.symm b,σ.injective.ne e,σ.injective.ne (Ne.symm e),
    or_self,↓reduceIte,sub_zero]
  exact reciprocity dis

variable [Fintype X]

theorem fan (cyc : σ.IsCycleOn (↑(univ : Finset X))) (b : X) :
    ∑ i, bend σ p i = 2 * (bend σ p b + ∑ j, angle σ p b j) :=
  chord_sum cyc b h.step _ _ (by simp [angle]) (by simp [angle]) h.differences

omit h in
/-- Choose the leftmost of the lowest vertices. All other
directions from it have argument in [0, π). -/
theorem support [Nonempty X] (p : X → ℂ) :
    ∃ b, ∀ j, 0 ≤ (p j - p b).arg ∧ (p j - p b).arg < π := by
  obtain ⟨r,_,m⟩ := exists_min_image univ (fun i => (p i).im) univ_nonempty
  let s := univ.filter fun i => (p i).im = (p r).im
  obtain ⟨b,q,n⟩ := exists_min_image s (fun i => (p i).re)
    ⟨r,mem_filter.mpr ⟨mem_univ _,rfl⟩⟩
  refine ⟨b,fun j => ?_⟩
  have t := (mem_filter.mp q).2
  have v := m j (mem_univ j)
  refine ⟨Complex.arg_nonneg_iff.mpr (by simp [t,v]),(Complex.arg_le_pi _).lt_of_ne ?_⟩
  intro eq
  obtain ⟨e,g⟩ := Complex.arg_eq_pi_iff.mp eq
  rw [Complex.sub_re] at e
  rw [Complex.sub_im,sub_eq_zero] at g
  exact not_lt.mpr (n j (mem_filter.mpr ⟨mem_univ _,g.trans t⟩)) (sub_neg.mp e)

theorem fan_value {b : X}
    (top : ∀ j, 0 ≤ (p j - p b).arg ∧ (p j - p b).arg < π) :
    ∑ j, angle σ p b j = (p (σ.symm b)-p b).arg - (p (σ b)-p b).arg := by
  let a (j) := (p j - p b).arg
  have e (j) : angle σ p b j =
      (if σ j = b then a (σ.symm b) else a (σ j)) - (if j = b then a (σ b) else a j) := by
    by_cases i : j = b
    · subst j
      simp [angle,h.step]
    by_cases j' : σ j = b
    · have sj : σ.symm b = j := σ.symm_apply_eq.mpr j'.symm
      simp [angle,i,j',sj]
    rw [angle,if_neg (not_or.mpr ⟨Ne.symm i,Ne.symm j'⟩),if_neg i,if_neg j']
    exact swing_arg (sub_ne_zero.mpr (h.inj.ne i)) (by linarith [top (σ j),top j])
      (by linarith [top (σ j),top j])
  rw [sum_congr rfl (fun i _ => e i),sum_sub_distrib,Equiv.sum_comp σ
    (fun j => if j = b then a (σ.symm b) else a j),← sum_sub_distrib]
  rw [sum_eq_single b]
  · simp [a]
  · intro j _ n
    simp [n]
  simp

/-- The total signed angle is one full turn, in either direction. -/
theorem total_turn [Nonempty X] (cyc : σ.IsCycleOn (↑(univ : Finset X))) :
    |∑ i, bend σ p i| = 2 * π := by
  obtain ⟨b,t⟩ := support p
  rw [h.fan cyc b,h.fan_value t,bend,swing,neg_sub,turn]
  split
  · rw [show ∀ x y : ℝ, π - (x - y + 2*π) + (x-y) = -π by intros;ring]
    rw [mul_neg,abs_neg,abs_of_pos (by positivity)]
  rw [add_zero,sub_add_cancel,abs_of_pos (by positivity)]

end Simple


end
end PolygonDissection.Research.RowGraph.Secant
end

section
-- Source: PolygonDissection/RigidAffineColumns.lean
-- import hoisted: import PolygonDissection.ProblemNormalization

/-! The affine formula shared by rigid area and finite orbit barycentres. -/
namespace PolygonDissection.ProblemArea
open ProblemStatement ProblemNormalization
noncomputable section

def linearColumns (u v : Plane) : Plane →ₗ[ℝ] Plane where
  toFun p := (p.1*u.1+p.2*v.1,p.1*u.2+p.2*v.2)
  map_add' p q := by apply Prod.ext <;> dsimp <;> ring
  map_smul' t p := by apply Prod.ext <;> dsimp <;> ring

/-- Affinity of every rigid motion follows from the already checked
distance-square interpolation theorem. -/
theorem rigid_affine (f : RigidMotion) (p : Plane) :
    f.toEquiv p = f.toEquiv (0,0) +
      linearColumns (f.toEquiv (1,0)-f.toEquiv (0,0))
        (f.toEquiv (0,1)-f.toEquiv (0,0)) p := by
  have hp : mix (mix (0,0) (1,0) (2*p.1))
      (mix (0,0) (0,1) (2*p.2)) (1/2) = p := by
    apply Prod.ext <;> dsimp [mix] <;> ring
  have h := congrArg f.toEquiv hp
  rw [rigid_preserves_mix, rigid_preserves_mix, rigid_preserves_mix] at h
  rw [← h]
  apply Prod.ext <;> dsimp [mix,linearColumns] <;> ring

end
end PolygonDissection.ProblemArea
end

section
-- Source: PolygonDissection/LeafRigidCorners.lean
-- import hoisted: import PolygonDissection.ProblemNormalizationTransport
-- import hoisted: import PolygonDissection.CornerSlots

/-! Rigid transport of the intrinsic true-corner predicate.
No chosen polygon vertex list or kernel numbering is used.
The local straightness predicate is defined on the actual frontier.
The equivalence with retained raw corners is a separate geometric obligation.
Unverified draft. -/
namespace PolygonDissection.LeafRigidCorners
open ProblemStatement ProblemNormalization Set
noncomputable section

/-- A boundary point lies strictly inside a locally straight boundary segment. -/
def locallyStraight (P : Set Plane) (p : Plane) : Prop :=
  ∃ U : Set Plane, IsOpen U ∧ p ∈ U ∧
    ∃ a b : Plane, a ≠ b ∧
      (∃ t : ℝ, 0 < t ∧ t < 1 ∧ p = mix a b t) ∧
      frontier P ∩ U = segment ℝ a b ∩ U

def trueCorner (P : Set Plane) (p : Plane) : Prop :=
  p ∈ frontier P ∧ ¬ locallyStraight P p

theorem rigid_scale (f : RigidMotion) : ScaleLaw f.toEquiv 1 := by
  intro x y
  simpa only [one_mul] using f.preserves x y

theorem image_inter_equiv (f : Plane ≃ Plane) (A B : Set Plane) :
    f '' (A ∩ B) = f '' A ∩ f '' B := by
  ext z
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨⟨x,hx.1,rfl⟩,⟨x,hx.2,rfl⟩⟩
  · rintro ⟨⟨x,hx,rfl⟩,⟨y,hy,h⟩⟩
    exact ⟨x,⟨hx, (f.injective h).symm ▸ hy⟩,rfl⟩

theorem straight_image (f : RigidMotion) {P : Set Plane} {p : Plane}
    (h : locallyStraight P p) :
    locallyStraight (f.toEquiv '' P) (f.toEquiv p) := by
  let H := scaleHomeomorph f.toEquiv 1 one_ne_zero (rigid_scale f)
  obtain ⟨U,hU,hp,a,b,hab,⟨t,ht,ht',he⟩,hseg⟩ := h
  refine ⟨H '' U,H.isOpenMap U hU,⟨p,hp,rfl⟩,
    f.toEquiv a,f.toEquiv b,fun h => hab (f.toEquiv.injective h),
    ⟨t,ht,ht',?_⟩,?_⟩
  · rw [he, rigid_preserves_mix]
  · change frontier (H '' P) ∩ H '' U =
      segment ℝ (f.toEquiv a) (f.toEquiv b) ∩ H '' U
    rw [← H.image_frontier]
    change f.toEquiv '' frontier P ∩ f.toEquiv '' U = _
    rw [← image_inter_equiv, hseg, image_inter_equiv,
      image_segment_of_scaleLaw _ 1 (rigid_scale f)]
    rfl

def inverseMotion (f : RigidMotion) : RigidMotion where
  toEquiv := f.toEquiv.symm
  preserves := by
    intro x y
    have h := f.preserves (f.toEquiv.symm x) (f.toEquiv.symm y)
    simpa only [Equiv.apply_symm_apply] using h.symm

theorem straight_image_iff (f : RigidMotion) (P : Set Plane) (p : Plane) :
    locallyStraight (f.toEquiv '' P) (f.toEquiv p) ↔ locallyStraight P p := by
  constructor
  · intro h
    have hh := straight_image (inverseMotion f) h
    change locallyStraight (f.toEquiv.symm '' (f.toEquiv '' P))
      (f.toEquiv.symm (f.toEquiv p)) at hh
    rw [Set.image_image] at hh
    have he : (fun x : Plane => f.toEquiv.symm (f.toEquiv x)) = id := by
      funext x
      exact f.toEquiv.symm_apply_apply x
    rw [he, Set.image_id] at hh
    simpa only [Equiv.symm_apply_apply] using hh
  · exact straight_image f

theorem trueCorner_image_iff (f : RigidMotion) (P : Set Plane) (p : Plane) :
    trueCorner (f.toEquiv '' P) (f.toEquiv p) ↔ trueCorner P p := by
  let H := scaleHomeomorph f.toEquiv 1 one_ne_zero (rigid_scale f)
  unfold trueCorner
  rw [straight_image_iff]
  change H p ∈ frontier (H '' P) ∧ _ ↔ _
  rw [← H.image_frontier, H.injective.mem_set_image]

end
end PolygonDissection.LeafRigidCorners
end

section
-- Source: PolygonDissection/LeafTreeSupport.lean
-- import hoisted: import PolygonDissection.LeafComponentCount

/-! A finite support with at most |V|-1 edges and no isolated vertices
has two distinct degree-one vertices. A slot component supported on
such a graph must have a leaf at each of them. No walk order is used. -/
namespace PolygonDissection.LeafTreeSupport
open scoped BigOperators
open LeafPairTransport
noncomputable section

variable {V E : Type*} [Fintype V] [Fintype E]
variable (u v : E → V)

def degree (x : V) : ℕ := by
  classical
  exact ∑ e, ((if u e = x then 1 else 0) + (if v e = x then 1 else 0))

theorem degree_sum :
    ∑ x, degree u v x = 2 * Fintype.card E := by
  classical
  unfold degree
  rw [Finset.sum_comm]
  simp only [Finset.sum_add_distrib]
  have h₁ (e : E) : (∑ x : V, if u e = x then (1 : ℕ) else 0) = 1 := by
    rw [Finset.sum_eq_single (u e)]
    · simp
    · intro b _ hb
      simp [Ne.symm hb]
    · simp
  have h₂ (e : E) : (∑ x : V, if v e = x then (1 : ℕ) else 0) = 1 := by
    rw [Finset.sum_eq_single (v e)]
    · simp
    · intro b _ hb
      simp [Ne.symm hb]
    · simp
  simp [h₁,h₂,two_mul,Nat.mul_comm]

def incident (x : V) (e : E) : Prop := u e = x ∨ v e = x

theorem degree_pos {x : V} {e : E} (h : incident u v x e) :
    0 < degree u v x := by
  classical
  unfold degree
  have hle := Finset.single_le_sum
    (f := fun e : E => (if u e = x then (1 : ℕ) else 0) +
      (if v e = x then 1 else 0))
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ e)
  rcases h with h | h
  · simp [h] at hle
    omega
  · simp [h] at hle
    omega

theorem degree_one_unique {x : V} {e e' : E}
    (hdeg : degree u v x = 1)
    (h : incident u v x e) (h' : incident u v x e') : e = e' := by
  classical
  by_contra hne
  let w : E → ℕ := fun j =>
    (if u j = x then 1 else 0) + (if v j = x then 1 else 0)
  have hpos : 1 ≤ w e := by
    rcases h with h | h <;> simp [w,h]
  have hpos' : 1 ≤ w e' := by
    rcases h' with h | h <;> simp [w,h]
  have hle : (∑ j ∈ ({e,e'} : Finset E), w j) ≤ ∑ j, w j :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (by
      intro i _ _
      exact Nat.zero_le _)
  have hs : (∑ j ∈ ({e,e'} : Finset E), w j) = w e + w e' := by
    simp [hne]
  change (∑ j, w j) = 1 at hdeg
  omega

/-- The support need not be connected. The edge-count inequality is
supplied by the ambient tree's incidence kernel, not by enumeration. -/
theorem two_degree_one (hn : 0 < Fintype.card V)
    (hcount : Fintype.card E + 1 ≤ Fintype.card V)
    (hincident : ∀ x, ∃ e, incident u v x e) :
    ∃ x y : V, x ≠ y ∧ degree u v x = 1 ∧ degree u v y = 1 := by
  classical
  let S := Finset.univ.filter (fun x : V => degree u v x = 1)
  have hpos (x : V) : 0 < degree u v x := by
    obtain ⟨e,he⟩ := hincident x
    exact degree_pos u v he
  have hpoint (x : V) : 2 ≤ degree u v x + (if x ∈ S then 1 else 0) := by
    by_cases h : degree u v x = 1
    · simp [S,h]
    · have hp := hpos x
      simp [S,h]
      omega
  have hsum := Finset.sum_le_sum (s := (Finset.univ : Finset V))
    (fun x _ => hpoint x)
  rw [Finset.sum_add_distrib,degree_sum] at hsum
  have hs : (∑ x : V, if x ∈ S then (1 : ℕ) else 0) = S.card := by
    rw [← Finset.sum_filter]
    simp
  rw [hs] at hsum
  have hconst : (∑ _x : V, (2 : ℕ)) = 2 * Fintype.card V := by simp [Nat.mul_comm]
  rw [hconst] at hsum
  have hcard : 1 < S.card := by omega
  obtain ⟨x,hx,y,hy,hne⟩ := Finset.one_lt_card.mp hcard
  exact ⟨x,y,hne,(Finset.mem_filter.mp hx).2,(Finset.mem_filter.mp hy).2⟩

section Slots
variable {D : Type*} (vertex : D → V) (edge : D → E) (I : D → D)
variable (hIvertex : ∀ d, vertex (I d) = vertex d)
variable (hIdiff : ∀ d, I d ≠ d → edge (I d) ≠ edge d)
variable (hslot : ∀ d, incident u v (vertex d) (edge d))

include hIvertex hIdiff hslot in
/-- A degree-one vertex in the core support admits only fixed I-slots. -/
theorem leaf_of_degree_one (d : D)
    (h : degree u v (vertex d) = 1) : I d = d := by
  by_contra hn
  apply hIdiff d hn
  apply degree_one_unique u v h
  · rw [← hIvertex d]
    exact hslot (I d)
  · exact hslot d

include hIvertex hIdiff hslot in
/-- Use the slot type of one actual C/I orbit as D. All support
vertices have a slot because C crosses to the opposite half-edge.
This theorem supplies two leaves at distinct geometric vertices;
the verified component count already bounds the total by two. -/
theorem two_leaves_distinct_vertices
    (hn : 0 < Fintype.card V)
    (hcount : Fintype.card E + 1 ≤ Fintype.card V)
    (hincident : ∀ x, ∃ e, incident u v x e)
    (hsurj : Function.Surjective vertex) :
    ∃ a b : D, I a = a ∧ I b = b ∧ vertex a ≠ vertex b := by
  obtain ⟨x,y,hxy,hx,hy⟩ := two_degree_one u v hn hcount hincident
  obtain ⟨a,ha⟩ := hsurj x
  obtain ⟨b,hb⟩ := hsurj y
  refine ⟨a,b,leaf_of_degree_one u v vertex edge I hIvertex hIdiff hslot a
    (ha.symm ▸ hx),leaf_of_degree_one u v vertex edge I hIvertex hIdiff hslot b
    (hb.symm ▸ hy),?_⟩
  rw [ha,hb]
  exact hxy

end Slots
end
end PolygonDissection.LeafTreeSupport
end

section
-- Source: PolygonDissection/ProblemArea.lean
-- Modified for Lean 4.32.2 by the RegularJordan port; upstream 757b4a18, Apache-2.0.
-- import hoisted: import PolygonDissection.RigidAffineColumns
-- import hoisted: import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
-- import hoisted: import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
-- import hoisted: import Mathlib.LinearAlgebra.Basis.Fin
-- import hoisted: import Mathlib.Analysis.Convex.Combination

/-! Measure interpretation of the scalar area equality. This module is
independent of finite certificates and of the leaf realization argument.
Target build and axiom audit required. -/
namespace PolygonDissection.ProblemArea
open ProblemStatement ProblemNormalization MeasureTheory Set
open scoped ENNReal BigOperators
noncomputable section

/-- Explicit product of the one-dimensional Lebesgue measures. -/
def planeVolume : Measure Plane :=
  (volume : Measure ℝ).prod (volume : Measure ℝ)

theorem planeVolume_eq_volume : planeVolume = (volume : Measure Plane) :=
  (Measure.volume_eq_prod ℝ ℝ).symm

local instance : Measure.IsAddHaarMeasure planeVolume := by
  unfold planeVolume
  infer_instance

def area (P : Set Plane) : ℝ≥0∞ := planeVolume P

theorem square_volume (s : ℝ) (hs : 0 ≤ s) :
    area (square s) = ENNReal.ofReal (s^2) := by
  have he : square s = Icc 0 s ×ˢ Icc 0 s := by
    ext p
    change (0 ≤ p.1 ∧ p.1 ≤ s ∧ 0 ≤ p.2 ∧ p.2 ≤ s) ↔
      ((0 ≤ p.1 ∧ p.1 ≤ s) ∧ (0 ≤ p.2 ∧ p.2 ≤ s))
    tauto
  rw [he, area, planeVolume, Measure.prod_prod, Real.volume_Icc, sub_zero,
    ← ENNReal.ofReal_mul hs, pow_two]

/-- Right unit triangle, including its boundary. -/
def unitRight : Set Plane := {p | 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.1+p.2 ≤ 1}

theorem unitRight_hull :
    convexHull ℝ ({(0,0),(1,0),(0,1)} : Set Plane) = unitRight := by
  apply Subset.antisymm
  · apply convexHull_min
    · intro p hp
      simp only [mem_insert_iff, mem_singleton_iff] at hp
      rcases hp with rfl | rfl | rfl <;> norm_num [unitRight]
    · intro x hx y hy a b ha hb hab
      change 0 ≤ x.1 ∧ 0 ≤ x.2 ∧ x.1+x.2 ≤ 1 at hx
      change 0 ≤ y.1 ∧ 0 ≤ y.2 ∧ y.1+y.2 ≤ 1 at hy
      change 0 ≤ a*x.1+b*y.1 ∧ 0 ≤ a*x.2+b*y.2 ∧
        (a*x.1+b*y.1)+(a*x.2+b*y.2) ≤ 1
      refine ⟨add_nonneg (mul_nonneg ha hx.1) (mul_nonneg hb hy.1),
        add_nonneg (mul_nonneg ha hx.2.1) (mul_nonneg hb hy.2.1), ?_⟩
      nlinarith [mul_nonneg ha (sub_nonneg.mpr hx.2.2),
        mul_nonneg hb (sub_nonneg.mpr hy.2.2)]
  · intro p hp
    change 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.1+p.2 ≤ 1 at hp
    let w : Fin 3 → ℝ := ![1-p.1-p.2,p.1,p.2]
    let z : Fin 3 → Plane := ![(0,0),(1,0),(0,1)]
    apply mem_convexHull_of_exists_fintype w z
    · intro i
      fin_cases i <;> simp [w] <;> linarith [hp.1,hp.2.1,hp.2.2]
    · simp [w, Fin.sum_univ_succ]
    · intro i
      fin_cases i <;> simp [z]
    · apply Prod.ext <;> simp [w,z,Fin.sum_univ_succ]

theorem unitRight_volume : area unitRight = ENNReal.ofReal (1/2 : ℝ) := by
  have hm : MeasurableSet unitRight := by
    unfold unitRight
    exact (measurableSet_le measurable_const measurable_fst).inter
      ((measurableSet_le measurable_const measurable_snd).inter
        (measurableSet_le (measurable_fst.add measurable_snd) measurable_const))
  unfold area planeVolume
  rw [Measure.prod_apply hm]
  have hf : (fun x : ℝ => (volume : Measure ℝ) (Prod.mk x ⁻¹' unitRight)) =
      (Icc (0:ℝ) 1).indicator (fun x => ENNReal.ofReal (1-x)) := by
    funext x
    by_cases hx : x ∈ Icc (0:ℝ) 1
    · have he : Prod.mk x ⁻¹' unitRight = Icc 0 (1-x) := by
        ext y
        change (0 ≤ x ∧ 0 ≤ y ∧ x+y ≤ 1) ↔ (0 ≤ y ∧ y ≤ 1-x)
        constructor
        · intro h
          exact ⟨h.2.1, by linarith [h.2.2]⟩
        · intro h
          exact ⟨hx.1,h.1,by linarith [h.2]⟩
      rw [he, indicator_of_mem hx, Real.volume_Icc, sub_zero]
    · have he : Prod.mk x ⁻¹' unitRight = ∅ := by
        ext y
        change (0 ≤ x ∧ 0 ≤ y ∧ x+y ≤ 1) ↔ False
        constructor
        · intro h
          exact hx ⟨h.1,by linarith [h.2.1,h.2.2]⟩
        · exact False.elim
      rw [he, indicator_of_notMem hx, measure_empty]
  rw [hf, lintegral_indicator measurableSet_Icc]
  have hle : (0:ℝ) ≤ 1 := by norm_num
  have hcont : Continuous (fun x:ℝ => 1-x) := by fun_prop
  have hi : IntegrableOn (fun x:ℝ => 1-x) (Icc 0 1) volume :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hle).mp (hcont.intervalIntegrable _ _)
  have hnn : ∀ᵐ x ∂(volume : Measure ℝ).restrict (Icc 0 1), 0 ≤ 1-x :=
    (ae_restrict_iff' measurableSet_Icc).2
      (Filter.Eventually.of_forall fun _ hx => sub_nonneg.mpr hx.2)
  rw [← ofReal_integral_eq_lintegral_ofReal hi hnn, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le hle]
  have h1 : IntervalIntegrable (fun _ : ℝ => (1:ℝ)) volume 0 1 :=
    continuous_const.intervalIntegrable _ _
  have h2 : IntervalIntegrable (fun x : ℝ => x) volume 0 1 :=
    continuous_id.intervalIntegrable _ _
  rw [intervalIntegral.integral_sub h1 h2, intervalIntegral.integral_const, integral_id]
  norm_num

theorem det_columns (u v : Plane) :
    LinearMap.det (linearColumns u v) = u.1*v.2-v.1*u.2 := by
  rw [← LinearMap.det_toMatrix (Module.Basis.finTwoProd ℝ), Matrix.det_fin_two]
  simp [LinearMap.toMatrix_apply, Module.Basis.finTwoProd_zero, Module.Basis.finTwoProd_one,
    Module.Basis.coe_finTwoProd_repr, linearColumns]

theorem triangle_volume (a : ℝ) (ha : 0 ≤ a) :
    area (triangle a) = ENNReal.ofReal (Real.sqrt 3*a^2/4) := by
  let u : Plane := (a,0)
  let v : Plane := (a/2,Real.sqrt 3*a/2)
  let L := linearColumns u v
  have himage : L '' unitRight = triangle a := by
    rw [← unitRight_hull, LinearMap.image_convexHull]
    unfold triangle
    congr 1
    simp only [image_insert_eq, image_singleton]
    have h0 : L (0,0) = (0,0) := by apply Prod.ext <;> simp [L,linearColumns]
    have h1 : L (1,0) = (a,0) := by apply Prod.ext <;> simp [L,u,linearColumns]
    have h2 : L (0,1) = (a/2,Real.sqrt 3*a/2) := by
      apply Prod.ext <;> simp [L,v,linearColumns]
    rw [h0,h1,h2]
  have hd : LinearMap.det L = Real.sqrt 3*a^2/2 := by
    rw [det_columns]
    dsimp [u,v]
    ring
  have hn : 0 ≤ Real.sqrt 3*a^2/2 := by positivity
  rw [← himage, area, Measure.addHaar_image_linearMap, hd, abs_of_nonneg hn]
  change ENNReal.ofReal (Real.sqrt 3*a^2/2) * area unitRight = _
  rw [unitRight_volume, ← ENNReal.ofReal_mul hn]
  congr 1
  ring

/-- Scalar equality is exactly equality of Lebesgue measures of the
two canonical polygons, not a new definition of area. -/
theorem canonical_equal_area (a s : ℝ) (ha : 0 ≤ a) (hs : 0 ≤ s) :
    area (triangle a) = area (square s) ↔ Real.sqrt 3*a^2 = 4*s^2 := by
  rw [triangle_volume a ha, square_volume s hs]
  have h₁ : 0 ≤ Real.sqrt 3*a^2/4 := by positivity
  have h₂ : 0 ≤ s^2 := sq_nonneg s
  constructor
  · intro h
    have h' := congrArg ENNReal.toReal h
    rw [ENNReal.toReal_ofReal h₁, ENNReal.toReal_ofReal h₂] at h'
    linarith
  · intro h
    congr 1
    linarith

theorem rigid_det_abs (f : RigidMotion) :
    |LinearMap.det (linearColumns (f.toEquiv (1,0)-f.toEquiv (0,0))
        (f.toEquiv (0,1)-f.toEquiv (0,0)))| = 1 := by
  let u := f.toEquiv (1,0)-f.toEquiv (0,0)
  let v := f.toEquiv (0,1)-f.toEquiv (0,0)
  have hu : u.1^2+u.2^2=1 := by
    have h := f.preserves (1,0) (0,0)
    norm_num [sqDist] at h
    simpa [u] using h
  have hv : v.1^2+v.2^2=1 := by
    have h := f.preserves (0,1) (0,0)
    norm_num [sqDist] at h
    simpa [v] using h
  have huv : (u.1-v.1)^2+(u.2-v.2)^2=2 := by
    have h := f.preserves (1,0) (0,1)
    dsimp [sqDist] at h
    dsimp [u,v]
    nlinarith [h]
  have ho : u.1*v.1+u.2*v.2=0 := by nlinarith [hu,hv,huv]
  have hd : (u.1*v.2-v.1*u.2)^2 = 1 := by
    calc
      _ = (u.1^2+u.2^2)*(v.1^2+v.2^2)-(u.1*v.1+u.2*v.2)^2 := by ring
      _ = 1 := by rw [hu,hv,ho]; norm_num
  change |LinearMap.det (linearColumns u v)| = 1
  rw [det_columns]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp (show (u.1*v.2-v.1*u.2)^2=(1:ℝ)^2 by simpa using hd) with h | h
  · rw [h,abs_one]
  · rw [h,abs_neg,abs_one]

theorem area_rigid_image (f : RigidMotion) (P : Set Plane) :
    area (f.toEquiv '' P) = area P := by
  let L := linearColumns (f.toEquiv (1,0)-f.toEquiv (0,0))
    (f.toEquiv (0,1)-f.toEquiv (0,0))
  let c := f.toEquiv (0,0)
  have he : (f.toEquiv : Plane → Plane) = (fun x => c+x) ∘ L :=
    funext (rigid_affine f)
  have ht : (fun x : Plane => c+x) '' (L '' P) =
      (fun x : Plane => -c+x) ⁻¹' (L '' P) := by
    ext x
    constructor
    · rintro ⟨y,hy,rfl⟩
      simpa [add_assoc] using hy
    · intro hx
      exact ⟨-c+x,hx,by simp [← add_assoc]⟩
  have he' : f.toEquiv '' P = (fun x : Plane => c+x) '' (L '' P) := by
    simpa only [Set.image_image, Function.comp_def] using
      congrArg (fun g : Plane → Plane => g '' P) he
  unfold area
  rw [he', ht, measure_preimage_add, Measure.addHaar_image_linearMap]
  rw [show |LinearMap.det L| = 1 from rigid_det_abs f, ENNReal.ofReal_one, one_mul]

theorem placed_equal_area (a s : ℝ) (ha : 0 ≤ a) (hs : 0 ≤ s)
    {T S : Set Plane} (hT : RigidImage (triangle a) T)
    (hS : RigidImage (square s) S) :
    area T = area S ↔ Real.sqrt 3*a^2 = 4*s^2 := by
  obtain ⟨f,rfl⟩ := hT
  obtain ⟨g,rfl⟩ := hS
  rw [area_rigid_image,area_rigid_image,canonical_equal_area a s ha hs]

/-- Alternative statement using actual equal Lebesgue area of the placed
regions. The positivity and rigid-image witnesses are unchanged. -/
def measureGeneralGoal (kind : Set Plane → Prop) : Prop :=
  ∀ a s : ℝ, 0 < a → 0 < s →
    ∀ T S : Set Plane, RigidImage (triangle a) T → RigidImage (square s) S →
      area T = area S → ¬ AtMostThree kind T S

theorem generalGoal_iff_measureGeneralGoal (kind : Set Plane → Prop) :
    GeneralGoal kind ↔ measureGeneralGoal kind := by
  constructor
  · intro h a s ha hs T S hT hS he
    exact h a s ha hs ((placed_equal_area a s ha.le hs.le hT hS).mp he) T S hT hS
  · intro h a s ha hs he T S hT hS
    exact h a s ha hs T S hT hS ((placed_equal_area a s ha.le hs.le hT hS).mpr he)

end
end PolygonDissection.ProblemArea
end

section
-- Source: PolygonDissection/ProblemNormalizationClosure.lean
-- import hoisted: import PolygonDissection.ProblemNormalizationTransport

/-! Gnorm: independent common-similarity normalization. Pending target build. -/
namespace PolygonDissection.ProblemNormalization
open ProblemStatement Set
noncomputable section

def dilation (c : ℝ) (hc : c ≠ 0) : Plane ≃ Plane where
  toFun p := (c*p.1,c*p.2)
  invFun p := (p.1/c,p.2/c)
  left_inv p := by apply Prod.ext <;> dsimp <;> field_simp
  right_inv p := by apply Prod.ext <;> dsimp <;> field_simp

theorem dilation_scale (c : ℝ) (hc : c ≠ 0) :
    ScaleLaw (dilation c hc) (c^2) := by
  intro x y
  dsimp [dilation,sqDist]
  ring

theorem dilation_square (s c : ℝ) (hs : 0 < s) (hc : 0 < c) :
    dilation c hc.ne' '' square s = square (c*s) := by
  ext p
  constructor
  · rintro ⟨x,hx,rfl⟩
    change 0 ≤ x.1 ∧ x.1 ≤ s ∧ 0 ≤ x.2 ∧ x.2 ≤ s at hx
    change 0 ≤ c*x.1 ∧ c*x.1 ≤ c*s ∧ 0 ≤ c*x.2 ∧ c*x.2 ≤ c*s
    exact ⟨mul_nonneg hc.le hx.1,mul_le_mul_of_nonneg_left hx.2.1 hc.le,
      mul_nonneg hc.le hx.2.2.1,mul_le_mul_of_nonneg_left hx.2.2.2 hc.le⟩
  · intro hp
    change 0 ≤ p.1 ∧ p.1 ≤ c*s ∧ 0 ≤ p.2 ∧ p.2 ≤ c*s at hp
    refine ⟨(p.1/c,p.2/c),?_,?_⟩
    · exact ⟨div_nonneg hp.1 hc.le,(div_le_iff₀ hc).2 (by simpa [mul_comm] using hp.2.1),
        div_nonneg hp.2.2.1 hc.le,(div_le_iff₀ hc).2 (by simpa [mul_comm] using hp.2.2.2)⟩
    · apply Prod.ext <;> dsimp [dilation] <;> field_simp [hc.ne']

def dilationLinear (c : ℝ) : Plane →ₗ[ℝ] Plane where
  toFun p := (c*p.1,c*p.2)
  map_add' x y := by apply Prod.ext <;> dsimp <;> ring
  map_smul' t x := by apply Prod.ext <;> change _ = _ <;> simp [mul_assoc,mul_comm,mul_left_comm]

theorem dilation_triangle (a c : ℝ) (hc : c ≠ 0) :
    dilation c hc '' triangle a = triangle (c*a) := by
  change dilationLinear c '' convexHull ℝ ({(0,0),(a,0),(a/2,Real.sqrt 3*a/2)} : Set Plane) = _
  rw [LinearMap.image_convexHull]
  unfold triangle
  congr 1
  simp only [Set.image_insert_eq, Set.image_singleton]
  have h₀ : dilationLinear c (0,0) = (0,0) := by apply Prod.ext <;> dsimp [dilationLinear] <;> ring
  have h₁ : dilationLinear c (a,0) = (c*a,0) := by apply Prod.ext <;> dsimp [dilationLinear] <;> ring
  have h₂ : dilationLinear c (a/2,Real.sqrt 3*a/2) =
      (c*a/2,Real.sqrt 3*(c*a)/2) := by apply Prod.ext <;> dsimp [dilationLinear] <;> ring
  rw [h₀,h₁,h₂]

theorem normalized_side (a s : ℝ) (ha : 0 < a) (hs : 0 < s)
    (h : Real.sqrt 3*a^2 = 4*s^2) : s⁻¹*a = unitAreaSide := by
  have hr : 0 < Real.sqrt (Real.sqrt 3) := Real.sqrt_pos.2 (Real.sqrt_pos.2 (by norm_num))
  have hr2 : (Real.sqrt (Real.sqrt 3))^2 = Real.sqrt 3 :=
    Real.sq_sqrt (Real.sqrt_nonneg 3)
  have he : (Real.sqrt (Real.sqrt 3)*a)^2 = (2*s)^2 := by
    rw [mul_pow,hr2,h]
    ring
  have hp : 0 < Real.sqrt (Real.sqrt 3)*a := mul_pos hr ha
  have hq : 0 < 2*s := by linarith
  have eq : Real.sqrt (Real.sqrt 3)*a = 2*s := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp he with h | h
    · exact h
    · linarith
  unfold unitAreaSide
  apply (eq_div_iff hr.ne').2
  field_simp [hs.ne']
  nlinarith [eq]

theorem normalize_dissection (a s : ℝ) (ha : 0 < a) (hs : 0 < s)
    (harea : Real.sqrt 3*a^2 = 4*s^2) {T S : Set Plane}
    (hT : RigidImage (triangle a) T) (hS : RigidImage (square s) S)
    (h : AtMostThree SimplePolygon T S) :
    AtMostThree SimplePolygon (triangle unitAreaSide) (square 1) := by
  obtain ⟨f,hf⟩ := hT
  obtain ⟨g,hg⟩ := hS
  obtain ⟨n,hn,hd⟩ := h
  have hc : 0 < s⁻¹ := inv_pos.mpr hs
  let D := dilation s⁻¹ hc.ne'
  let L := f.toEquiv.symm.trans D
  let R := g.toEquiv.symm.trans D
  have hf1 : ScaleLaw f.toEquiv 1 := by intro x y; simpa using f.preserves x y
  have hg1 : ScaleLaw g.toEquiv 1 := by intro x y; simpa using g.preserves x y
  have hL : ScaleLaw L ((s⁻¹)^2) := by
    change ScaleLaw (D ∘ f.toEquiv.symm) ((s⁻¹)^2)
    simpa only [mul_one] using scaleLaw_comp f.toEquiv.symm D 1 ((s⁻¹)^2)
      (by simpa using scaleLaw_symm f.toEquiv 1 one_ne_zero hf1) (dilation_scale _ _)
  have hR : ScaleLaw R ((s⁻¹)^2) := by
    change ScaleLaw (D ∘ g.toEquiv.symm) ((s⁻¹)^2)
    simpa only [mul_one] using scaleLaw_comp g.toEquiv.symm D 1 ((s⁻¹)^2)
      (by simpa using scaleLaw_symm g.toEquiv 1 one_ne_zero hg1) (dilation_scale _ _)
  have hLi : L '' T = triangle unitAreaSide := by
    rw [← hf]
    change (D ∘ f.toEquiv.symm) '' (f.toEquiv '' triangle a) = _
    rw [Set.image_image]
    have he : (D ∘ f.toEquiv.symm) ∘ f.toEquiv = D := by
      funext x; simp [Function.comp_def]
    change ((D ∘ f.toEquiv.symm) ∘ f.toEquiv) '' triangle a = _
    rw [he]
    rw [dilation_triangle,normalized_side a s ha hs harea]
  have hRi : R '' S = square 1 := by
    rw [← hg]
    change (D ∘ g.toEquiv.symm) '' (g.toEquiv '' square s) = _
    rw [Set.image_image]
    have he : (D ∘ g.toEquiv.symm) ∘ g.toEquiv = D := by
      funext x; simp [Function.comp_def]
    change ((D ∘ g.toEquiv.symm) ∘ g.toEquiv) '' square s = _
    rw [he]
    rw [dilation_square s s⁻¹ hs hc, inv_mul_cancel₀ hs.ne']
  have hnew := dissection_transport L R ((s⁻¹)^2) (pow_ne_zero 2 hc.ne') hL hR hd
  rw [hLi,hRi] at hnew
  exact ⟨n,hn,hnew⟩

theorem general_of_simple (h : simpleGoal) : generalSimpleGoal := by
  intro a s ha hs he T S hT hS hd
  exact h (normalize_dissection a s ha hs he hT hS hd)

end
end PolygonDissection.ProblemNormalization
end

section
-- Source: PolygonDissection/RegularClosedFromSectors.lean
-- import hoisted: import PolygonDissection.LocalSectors

open Set
namespace PolygonDissection.RegularClosedFromSectors

/-- A preconnected region avoiding a closed set's boundary lies entirely inside
or entirely outside. -/
theorem side_dichotomy {X : Type*} [TopologicalSpace X] (P S : Set X)
    (hP : IsClosed P) (hS : IsPreconnected S) (havoid : Disjoint S (frontier P)) :
    S ⊆ interior P ∨ S ⊆ Pᶜ := by
  apply hS.subset_or_subset isOpen_interior hP.isOpen_compl
    (Set.disjoint_left.mpr (fun x hx hn => hn (interior_subset hx)))
  intro x hx
  by_cases hp : x ∈ P
  · left
    by_contra hn
    exact Set.disjoint_left.mp havoid hx (by rw [hP.frontier_eq]; exact ⟨hp, hn⟩)
  · exact Or.inr hp

/-- The topology supplied by two sectors makes the trace of closure(interior P)
open in the boundary. Sector construction is a separate geometric obligation. -/
theorem trace_open_of_local_sides {X : Type*} [TopologicalSpace X]
    (P : Set X) (hP : IsClosed P)
    (hlocal : ∀ p ∈ frontier P, ∃ U A B : Set X,
      IsOpen U ∧ p ∈ U ∧ IsPreconnected A ∧ IsPreconnected B ∧
      U \ frontier P = A ∪ B ∧
      U ∩ frontier P ⊆ closure A ∧ U ∩ frontier P ⊆ closure B) :
    IsOpen {p : frontier P | (p : X) ∈ closure (interior P)} := by
  apply isOpen_iff_mem_nhds.mpr
  intro p hp
  obtain ⟨U,A,B,hU,hpU,hA,hB,hsides,hclA,hclB⟩ := hlocal p p.property
  have hsubA : A ⊆ U \ frontier P := by rw [hsides]; exact subset_union_left
  have hsubB : B ⊆ U \ frontier P := by rw [hsides]; exact subset_union_right
  have hdisA : Disjoint A (frontier P) :=
    Set.disjoint_left.mpr (fun x hx hf => (hsubA hx).2 hf)
  have hdisB : Disjoint B (frontier P) :=
    Set.disjoint_left.mpr (fun x hx hf => (hsubB hx).2 hf)
  obtain ⟨x,hxU,hxI⟩ := mem_closure_iff.mp hp U hU hpU
  have hxF : x ∉ frontier P := by
    rw [hP.frontier_eq]
    exact fun h => h.2 hxI
  have hxside : x ∈ A ∪ B := by rw [← hsides]; exact ⟨hxU,hxF⟩
  have hprop : U ∩ frontier P ⊆ closure (interior P) := by
    rcases hxside with hxA | hxB
    · rcases side_dichotomy P A hP hA hdisA with hi | ho
      · exact hclA.trans (closure_mono hi)
      · exact False.elim (ho hxA (interior_subset hxI))
    · rcases side_dichotomy P B hP hB hdisB with hi | ho
      · exact hclB.trans (closure_mono hi)
      · exact False.elim (ho hxB (interior_subset hxI))
  have hopen : IsOpen ((Subtype.val : frontier P → X) ⁻¹' U) :=
    hU.preimage continuous_subtype_val
  exact Filter.mem_of_superset (hopen.mem_nhds hpU)
    (fun q hq => hprop ⟨hq,q.property⟩)

/-- Connected boundary propagates local interior adherence to every boundary
point. No connectedness of interior P or of the exterior is needed. -/
theorem regular_closed_of_trace_open {X : Type*} [TopologicalSpace X]
    [PreconnectedSpace X] (P : Set X) (hP : IsClosed P)
    (hne : (interior P).Nonempty) (hproper : interior P ≠ univ)
    (hconn : IsPreconnected (frontier P))
    (hopen : IsOpen {p : frontier P | (p : X) ∈ closure (interior P)}) :
    closure (interior P) = P := by
  letI : PreconnectedSpace (frontier P) := isPreconnected_iff_preconnectedSpace.mp hconn
  let C : Set (frontier P) := {p | (p : X) ∈ closure (interior P)}
  have hclosed : IsClosed C := isClosed_closure.preimage continuous_subtype_val
  have hcnonempty : C.Nonempty := by
    obtain ⟨x,hx⟩ := nonempty_frontier_iff.mpr ⟨hne,hproper⟩
    have hxcl : x ∈ closure (interior P) := hx.1
    have hxP : x ∈ P := closure_minimal interior_subset hP hxcl
    have hxnot : x ∉ interior P := by simpa only [interior_interior] using hx.2
    exact ⟨⟨x, by rw [hP.frontier_eq]; exact ⟨hxP,hxnot⟩⟩, hxcl⟩
  have hCall : C = univ := by
    rcases isClopen_iff.mp (show IsClopen C from ⟨hclosed,hopen⟩) with h | h
    · exact False.elim (hcnonempty.ne_empty h)
    · exact h
  apply Set.Subset.antisymm (closure_minimal interior_subset hP)
  intro x hx
  by_cases hi : x ∈ interior P
  · exact subset_closure hi
  · have hxf : x ∈ frontier P := by rw [hP.frontier_eq]; exact ⟨hx,hi⟩
    have : (⟨x,hxf⟩ : frontier P) ∈ C := by rw [hCall]; trivial
    exact this

theorem regular_closed_of_local_sides {X : Type*} [TopologicalSpace X]
    [PreconnectedSpace X] (P : Set X) (hP : IsClosed P)
    (hne : (interior P).Nonempty) (hproper : interior P ≠ univ)
    (hconn : IsPreconnected (frontier P))
    (hlocal : ∀ p ∈ frontier P, ∃ U A B : Set X,
      IsOpen U ∧ p ∈ U ∧ IsPreconnected A ∧ IsPreconnected B ∧
      U \ frontier P = A ∪ B ∧
      U ∩ frontier P ⊆ closure A ∧ U ∩ frontier P ⊆ closure B) :
    closure (interior P) = P :=
  regular_closed_of_trace_open P hP hne hproper hconn
    (trace_open_of_local_sides P hP hlocal)

/-- Once the local-sector construction is supplied, interior disjointness
forces even the boundary of the first part to avoid the other interior. -/
theorem local_sides_prevent_boundary_intrusion {X : Type*} [TopologicalSpace X]
    [PreconnectedSpace X] (P Q : Set X) (hP : IsClosed P)
    (hne : (interior P).Nonempty) (hproper : interior P ≠ univ)
    (hconn : IsPreconnected (frontier P))
    (hlocal : ∀ p ∈ frontier P, ∃ U A B : Set X,
      IsOpen U ∧ p ∈ U ∧ IsPreconnected A ∧ IsPreconnected B ∧
      U \ frontier P = A ∪ B ∧
      U ∩ frontier P ⊆ closure A ∧ U ∩ frontier P ⊆ closure B)
    (hdisjoint : Disjoint (interior P) (interior Q)) :
    Disjoint P (interior Q) := by
  rw [← regular_closed_of_local_sides P hP hne hproper hconn hlocal]
  exact hdisjoint.closure_left isOpen_interior

end PolygonDissection.RegularClosedFromSectors

#print axioms PolygonDissection.RegularClosedFromSectors.side_dichotomy

#print axioms PolygonDissection.RegularClosedFromSectors.trace_open_of_local_sides

#print axioms PolygonDissection.RegularClosedFromSectors.regular_closed_of_trace_open

#print axioms PolygonDissection.RegularClosedFromSectors.regular_closed_of_local_sides

#print axioms PolygonDissection.RegularClosedFromSectors.local_sides_prevent_boundary_intrusion
end

section
-- Source: PolygonDissection/Research/LeafTransport/LocalWalk.lean
-- Modified for Lean 4.32.2 by the RegularJordan port; upstream 757b4a18, Apache-2.0.
-- import hoisted: import PolygonDissection.Research.LeafTransport.CornerTree

/-! # Using component rank for walks given in the full angle graph -/
namespace PolygonDissection.Research.LeafTransport.CornerTree
open SimpleGraph LeafVDComponent
variable {U W : Type*} {G : SimpleGraph U} {H : SimpleGraph W}

private theorem getVert_map (f : G →g H) {a b : U} (p : G.Walk a b) (i : ℕ) :
    (p.map f).getVert i = f (p.getVert i) := by
  induction p generalizing i with
  | nil => rfl
  | cons h p ih => cases i with
    | zero => rfl
    | succ i => exact ih i

private theorem nonbacktracking_map (f : G →g H) (hf : Function.Injective f)
    {a b : U} (p : G.Walk a b) : Nonbacktracking (p.map f) ↔ Nonbacktracking p := by
  unfold Nonbacktracking
  simp only [getVert_map, hf.ne_iff, Walk.length_map]

/-- A walk in a vertex set closed under adjacency lifts without any path choice. -/
private def restrictWalk (s : Set U) (hs : ∀ a ∈ s, ∀ b, G.Adj a b → b ∈ s) :
    {a b : U} → (p : G.Walk a b) → (ha : a ∈ s) → (hb : b ∈ s) →
      (G.induce s).Walk ⟨a,ha⟩ ⟨b,hb⟩
  | _, _, .nil, _, _ => .nil
  | a, _, .cons (v := z) h p, ha, hb =>
    .cons (show (G.induce s).Adj ⟨a,ha⟩ ⟨z,hs a ha z h⟩ from h) (restrictWalk s hs p _ hb)

private theorem map_restrict (s : Set U) (hs) {a b : U} (p : G.Walk a b) (ha hb) :
    (restrictWalk s hs p ha hb).map (SimpleGraph.Embedding.induce s).toHom = p := by
  induction p with
  | nil => rfl
  | cons h p ih => simp only [restrictWalk, Walk.map_cons]; congr 1; apply ih

variable {V E : Type*} (u v : E → V) (r : V)

private def member : Set (V ⊕ E) := Sum.elim (Connected u v r) (fun e => Connected u v r (u e))

private theorem closed_mem (a : V ⊕ E) (ha : a ∈ member u v r) (b : V ⊕ E)
    (h : (subdivision u v).Adj a b) : b ∈ member u v r := by
  cases a with
  | inl x =>
    cases b with
    | inl y => exact False.elim h
    | inr e =>
      change Connected u v r x at ha
      rcases h with h|h <;> subst x
      · exact ha
      · exact (edge_connected_iff u v r e).mpr ha
  | inr e =>
    cases b with
    | inr f => exact False.elim h
    | inl x =>
      rcases h with h|h <;> subst x
      · exact ha
      · exact (edge_connected_iff u v r e).mp ha

private def localVertex : member u v r → CV u v r ⊕ CE u v r
  | ⟨.inl x,h⟩ => .inl ⟨x,h⟩
  | ⟨.inr e,h⟩ => .inr ⟨e,h⟩

private def localHom : (subdivision u v).induce (member u v r) →g
    subdivision (src u v r) (dst u v r) where
  toFun := localVertex u v r
  map_rel' := by
    rintro ⟨x|e,hx⟩ ⟨y|f,hy⟩ ha
    · exact False.elim ha
    · rcases ha with h|h
      · exact Or.inl (Subtype.ext h)
      · exact Or.inr (Subtype.ext h)
    · rcases ha with h|h
      · exact Or.inl (Subtype.ext h)
      · exact Or.inr (Subtype.ext h)
    · exact False.elim ha

/-- The two walks may be supplied in the *full* subdivided multigraph.
Only their component needs rank zero. Equality includes the complete ordered
sequence of intermediate owners and edge occurrences. -/
theorem walk_unique_at_rank_zero [Finite V] [Finite E] (ht : rank u v r = 0)
    {a b : V} (ha : Connected u v r a) (hb : Connected u v r b)
    (p q : (subdivision u v).Walk (.inl a) (.inl b))
    (hp : Nonbacktracking p) (hq : Nonbacktracking q) : p = q := by
  let s := member u v r
  let inc := (SimpleGraph.Embedding.induce (G := subdivision u v) s).toHom
  let loc := localHom u v r
  have inj : Function.Injective loc := by
    rintro ⟨x|e,hx⟩ ⟨y|f,hy⟩ h <;> cases h <;> rfl
  let lift := fun (w : (subdivision u v).Walk (.inl a) (.inl b)) =>
    restrictWalk s (closed_mem u v r) w ha hb
  have forget (w) : (lift w).map inc = w := map_restrict _ _ _ _ _
  have nb (w) (hw : Nonbacktracking w) : Nonbacktracking ((lift w).map loc) := by
    apply (nonbacktracking_map loc inj _).mpr
    apply (nonbacktracking_map inc Subtype.val_injective _).mp
    rwa [forget]
  have eq := component_walk_unique u v r ht _ _ (nb p hp) (nb q hq)
  have el := Walk.map_injective_of_injective inj _ _ eq
  exact (forget p).symm.trans ((congrArg (fun w => w.map inc) el).trans (forget q))

end PolygonDissection.Research.LeafTransport.CornerTree
end

section
-- Source: PolygonDissection/Research/LeafTransport/Projection.lean
-- import hoisted: import PolygonDissection.Research.LeafTransport.CornerTree
-- import hoisted: import PolygonDissection.Research.LeafTransport.Itinerary

/-! # Reading the chronological flag transport as a corner walk -/
namespace PolygonDissection.Research.LeafTransport.CornerTree
open SimpleGraph AlternatingLeaf LeafPairTransport

section
variable {V E : Type*} {u v : E → V} (x : ℕ → V) (e : ℕ → E)
    (depart : ∀ i, (subdivision u v).Adj (.inl (x i)) (.inr (e i)))
    (arrive : ∀ i, (subdivision u v).Adj (.inr (e i)) (.inl (x (i+1))))

/-- Project `n` successive crossing occurrences, starting at index `i`. -/
def route (i : ℕ) : (n : ℕ) → (subdivision u v).Walk (.inl (x i)) (.inl (x (i+n)))
  | 0 => .nil
  | n+1 => (Walk.cons (depart i) (.cons (arrive i) (route (i+1) n))).copy rfl
      (by rw [Nat.add_right_comm i 1 n, Nat.add_assoc])

private theorem route_length (i n : ℕ) : (route x e depart arrive i n).length = 2*n := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih => simp [route, Walk.length_cons, ih]; omega

/-- Looking inside a projected route recovers the actual edge occurrence. -/
theorem route_edge (i n j : ℕ) (hj : j < n) :
    (route x e depart arrive i n).getVert (2*j+1) = .inr (e (i+j)) := by
  induction n generalizing i j with
  | zero => omega
  | succ n ih =>
    cases j with
    | zero => simp [route, Walk.getVert_cons_succ]
    | succ j =>
      simp only [route, Walk.getVert_copy,
        show 2*(j+1)+1 = (2*j+1)+1+1 by omega, Walk.getVert_cons_succ]
      rw [ih _ _ (by omega), show i+1+j = i+(j+1) by omega]

/-- At even positions non-reversal compares corners; at odd positions it compares
edge *identities*. Distinct owners at a join suffice for the latter test. -/
theorem route_nonbacktracking (i n : ℕ)
    (hv : ∀ j, i ≤ j → j < i+n → x j ≠ x (j+1))
    (he : ∀ j, i ≤ j → j+1 < i+n → e j ≠ e (j+1)) :
    Nonbacktracking (route x e depart arrive i n) := by
  induction n generalizing i with
  | zero =>
    intro j hj
    rw [route_length] at hj
    omega
  | succ n ih =>
    intro j hj
    rw [route_length] at hj
    simp only [route, Walk.getVert_copy]
    cases j with
    | zero => simpa using hv i le_rfl (by omega)
    | succ j =>
      cases j with
      | zero =>
        cases n with
        | zero => omega
        | succ n => simpa [route, Walk.getVert_cons_succ] using he i le_rfl (by omega)
      | succ j =>
        apply ih (i+1) (fun j hj hj' => hv j (by omega) (by omega))
          (fun j hj hj' => he j (by omega) (by omega)) j
        rw [route_length]
        omega

end
section
variable {D V E : Type*} (u v : E → V) (vertex : D → V) (edge : D → E) (C I : D → D)
    (ends : ∀ d, (vertex d = u (edge d) ∧ vertex (C d) = v (edge d)) ∨
      (vertex d = v (edge d) ∧ vertex (C d) = u (edge d)))
    (join : ∀ d, vertex (I d) = vertex d)

include ends in
private theorem at_depart (a : D) (i : ℕ) : (subdivision u v).Adj
    (.inl (vertex (alt C I a (2*i)))) (.inr (edge (alt C I a (2*i)))) :=
  (ends _).elim (fun h => Or.inl h.1) (fun h => Or.inr h.1)

include ends join in
private theorem at_arrive (a : D) (i : ℕ) : (subdivision u v).Adj
    (.inr (edge (alt C I a (2*i)))) (.inl (vertex (alt C I a (2*(i+1))))) := by
  rw [join_step, join, cross_step]
  exact (ends _).elim (fun h => Or.inr h.2) (fun h => Or.inl h.2)

/-- The edges are read from the actual even-index departure flags. -/
def flagRoute (a : D) (n : ℕ) :=
  route (fun i => vertex (alt C I a (2*i))) (fun i => edge (alt C I a (2*i)))
    (at_depart u v vertex edge C I ends a) (at_arrive u v vertex edge C I ends join a) 0 n

theorem firstHit_nonbacktracking [Finite D] (hC : Function.Involutive C)
    (hI : Function.Involutive I) (across : ∀ e, u e ≠ v e)
    (sameEdge : ∀ d, edge (C d) = edge d)
    (changeEdge : ∀ d, I d ≠ d → edge (I d) ≠ edge d)
    (a : Leaf I) (k : ℕ) (hk : hit C I hC hI a.val a.property = 2*k+1) :
    Nonbacktracking (flagRoute u v vertex edge C I ends join a.val (k+1)) := by
  apply route_nonbacktracking
  · intro j _ _
    rw [join_step, join, cross_step]
    rcases ends (alt C I a.val (2*j)) with ⟨h1,h2⟩|⟨h1,h2⟩
    · rw [h1,h2]; apply across
    · rw [h1,h2]; exact (across _).symm
  · intro j _ hj
    have hn := hit_min C I hC hI a.val a.property
      (k := 2*j+1) (by omega) (by omega)
    have he := changeEdge _ hn
    rw [join_step]
    apply Ne.symm
    simpa only [cross_step, sameEdge] using he

end
end PolygonDissection.Research.LeafTransport.CornerTree
end

section
-- Source: PolygonDissection/Research/LeafTransport/Words.lean
-- import hoisted: import PolygonDissection.Research.LeafTransport.Itinerary
-- import hoisted: import PolygonDissection.ProblemStatement

/-! # Chronological words on flag occurrences

The word contains the departing flag of each crossing. Ownership and shore
are read from that flag. Local joins change the flag but contribute no letter.
A block may itself be the full word of an earlier transport. -/
namespace PolygonDissection.Research.LeafTransport
open AlternatingLeaf LeafPairTransport ProblemStatement

variable {X L P : Type*}

/-- Crossing occurrences up to, but excluding, the step at index `n`. -/
def crossings (C I : X → X) (a : X) : ℕ → List X
  | 0 => []
  | n+1 => if n % 2 = 0 then crossings C I a n ++ [alt C I a n] else crossings C I a n

/-- Apply a list of maps in chronological order. -/
def evalWord (letter : L → Equiv.Perm P) : List L → Equiv.Perm P
  | [] => Equiv.refl _
  | l :: ls => (letter l).trans (evalWord letter ls)

theorem evalWord_append (letter : L → Equiv.Perm P) (s t : List L) :
    evalWord letter (s ++ t) = (evalWord letter s).trans (evalWord letter t) := by
  induction s with
  | nil => rfl
  | cons l ls ih => rw [List.cons_append,evalWord,ih]; rfl

/-- Every prefix carries the actual initial point to its intermediate image. -/
theorem prefix_position (C I : X → X) (point : X → P) (emit : X → List L)
    (letter : L → Equiv.Perm P)
    (hc : ∀ x, evalWord letter (emit x) (point x) = point (C x))
    (hi : ∀ x, point (I x) = point x) (a : X) (n : ℕ) :
    evalWord letter ((crossings C I a n).flatMap emit) (point a) = point (alt C I a n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    by_cases hn : n % 2 = 0
    · simp only [crossings, hn, if_true, List.flatMap_append, List.flatMap_singleton,
        evalWord_append, Equiv.trans_apply, ih, hc, alt]
    · simpa only [crossings, hn, if_false, alt, hi] using ih

/-- The second-stage letters are the *expanded first-hit itineraries*.
The first- and second-stage choices of a partner may come from the old library. -/
theorem eliminated_word [Finite X] (C I : X → X)
    (hC : Function.Involutive C) (hI : Function.Involutive I) (h : UniqueOther C I)
    (J : Leaf I → Leaf I) (hJ : Function.Involutive J)
    (h₂ : UniqueOther (partner C I h) J) (a : Leaf J)
    (point : X → P) (motion : X → Equiv.Perm P)
    (hc : ∀ x, motion x (point x) = point (C x))
    (hi : ∀ x, point (I x) = point x) (hj : ∀ x : Leaf I, point (J x).val = point x.val) :
    let M := partner C I h
    let inner := fun x : Leaf I => crossings C I x.val (hit C I hC hI x.val x.property)
    let t := hit M J (partner_involutive C I hC hI h) hJ a.val a.property
    evalWord motion ((crossings M J a.val t).flatMap inner) (point a.val.val) =
      point (partner M J h₂ a).val.val := by
  dsimp only
  let M := partner C I h
  have hm := partner_involutive C I hC hI h
  rw [partner_eq_hit M J hm hJ h₂ a]
  apply prefix_position M J (fun x => point x.val) _ motion _ hj
  intro x
  dsimp only [M]
  rw [partner_eq_hit C I hC hI h x]
  simpa using prefix_position C I point (fun d => [d]) motion hc hi x.val
    (hit C I hC hI x.val x.property)

/-- Read the actual owner motion forwards on the source shore, backwards on
the target shore. The full Euclidean equivalence is used, including reflections. -/
def ownerLetter {O : Type*} (motion : O → RigidMotion)
    (owner : X → O) (back : X → Bool) (x : X) : Equiv.Perm Plane :=
  if back x then (motion (owner x)).toEquiv.symm else (motion (owner x)).toEquiv

theorem ownerLetter_reverse {O : Type*} (motion : O → RigidMotion) (owner : X → O)
    (back : X → Bool) (C : X → X) (ho : ∀ x, owner (C x) = owner x)
    (hb : ∀ x, back (C x) = !(back x)) (x : X) :
    ownerLetter motion owner back (C x) = (ownerLetter motion owner back x).symm := by
  simp only [ownerLetter, ho, hb]
  cases back x <;> rfl

theorem rigid_word_preserves {O : Type*} (motion : O → RigidMotion) (owner : X → O)
    (back : X → Bool) (word : List X) (x y : Plane) :
    let g := evalWord (ownerLetter motion owner back) word
    sqDist (g x) (g y) = sqDist x y := by
  induction word generalizing x y with
  | nil => rfl
  | cons l ls ih =>
    change sqDist (evalWord _ ls _) (evalWord _ ls _) = _
    rw [ih]
    simp only [ownerLetter]
    split
    · exact ((motion (owner l)).preserves _ _).symm.trans (by simp)
    · exact (motion (owner l)).preserves x y

end PolygonDissection.Research.LeafTransport
end

section
-- Source: PolygonDissection/Research/RowGraph/LoopSupport.lean
-- import hoisted: import PolygonDissection.Research.RowGraph.TangentTurn

/-! # Supporting sides of a loop with monotone turns -/
namespace PolygonDissection.Research.RowGraph
open Equiv Equiv.Perm Finset
open scoped Classical BigOperators ComplexConjugate Real
noncomputable section

namespace Aligned
variable {X : Type*} {m : ℕ} {σ : Perm X} [Fintype X] (cycle : σ.IsCycleOn (↑(univ : Finset X)))
    (card : Fintype.card X = m)
include cycle card
/-- Enumerating one face from any chosen side. -/
theorem orbit_bijective (x : X) : Function.Bijective (fun i : Fin m => (σ ^ i.val) x) := by
  rw [Fintype.bijective_iff_surjective_and_card, Fintype.card_fin]
  refine ⟨fun y => ?_,card.symm⟩
  obtain ⟨k,hk,e⟩ := cycle.exists_pow_eq (mem_univ x) (mem_univ y)
  rw [card_univ,card] at hk
  exact ⟨⟨k,hk⟩,e⟩

end Aligned

namespace Secant
open Aligned

/-- A closed chain turns clockwise once. The projection on a
left normal to its first side decreases, then increases. -/
theorem below_of_turns (h t l : ℕ → ℝ) (N : ℕ) (mono : Monotone t)
    (start : t 0 = 0) (last : t N = 2 * π) (close : h N = h 0)
    (pos : ∀ j, 0 ≤ l j)
    (step : ∀ j, h (j+1) - h j = -(l j * Real.sin (t j))) :
    ∀ j ≤ N, h j ≤ h 0 := by
  have down (j) (hj : t j ≤ π) : h j ≤ h 0 := by
    induction j with
    | zero => exact le_rfl
    | succ j ih =>
      have u := (mono j.le_succ).trans hj
      apply le_trans _ (ih u)
      rw [← sub_nonpos,step,neg_nonpos]
      exact mul_nonneg (pos _) (Real.sin_nonneg_of_nonneg_of_le_pi
        (start ▸ mono (Nat.zero_le j)) u)
  intro j hj
  rcases le_total (t j) π with d|a
  · exact down j d
  rw [← close]
  suffices ∀ k, j ≤ k → k ≤ N → h j ≤ h k from this N hj le_rfl
  intro k jk
  induction k, jk using Nat.le_induction with
  | base => exact fun _ => le_rfl
  | succ k hk ih =>
    intro hi
    apply le_trans (ih (k.le_succ.trans hi))
    rw [← sub_nonneg,step,neg_nonneg]
    apply mul_nonpos_of_nonneg_of_nonpos (pos _)
    have i := Real.sin_nonneg_of_nonneg_of_le_pi (sub_nonneg.mpr (a.trans (mono hk)))
      (show t k - π ≤ π by linarith [mono (k.le_succ.trans hi)])
    rwa [Real.sin_sub_pi,neg_nonneg] at i
/-- Support of a polygonal loop turning weakly clockwise exactly once.
Only nonzero steps are needed, including collinear subdivisions. -/
theorem loop_support {X : Type*} [Fintype X] {σ : Perm X} {p : X → ℂ}
    (cyc : σ.IsCycleOn (↑(univ : Finset X)))
    (ne : ∀ i, p (σ i) ≠ p i) (right : ∀ i, bend σ p i ≤ 0)
    (turn : ∑ i, bend σ p i = -(2 * π)) (x y : X) :
    (conj (p (σ x) - p x) * (p y - p x)).im ≤ 0 := by
  let N := Fintype.card X
  let i (j : ℕ) := (σ ^ j) x
  let e (j : ℕ) := p (σ (i j)) - p (i j)
  let b (k : X) := -bend σ p (σ k)
  let t (j : ℕ) := ∑ k ∈ Finset.range j, b (i k)
  let h (j : ℕ) := (conj (dir (e 0)) * (p (i j) - p x)).im
  have move (j) : i (j+1) = σ (i j) := by simp only [i,pow_succ',Perm.mul_apply]
  have zero : i 0 = x := by simp [i]
  have base : h 0 = 0 := by simp [h,zero]
  have close : h N = h 0 := by
    have endpt : i N = x := by simpa [N,i] using cyc.pow_card_apply (mem_univ x)
    simp [h,endpt,zero]
  have add (j) : t (j+1) = t j + b (i j) := sum_range_succ ..
  have mono : Monotone t := monotone_nat_of_le_succ fun j => by
    rw [add]; exact le_add_of_nonneg_right (neg_nonneg.mpr (right _))
  have turns : t N = 2 * π := by
    let u := Equiv.ofBijective _ (orbit_bijective cyc rfl x)
    rw [show t N = ∑ j : Fin N, b (u j) from
      (Fin.sum_univ_eq_sum_range (b ∘ i) N).symm,Equiv.sum_comp u]
    simp only [b,sum_neg_distrib,Equiv.sum_comp σ (bend σ p),turn,neg_neg]
  have d (j) : dir (e j) = conj (rot (t j)) * dir (e 0) := by
    induction j with
    | zero => simp [t]
    | succ j ih =>
      have a : swing (e j) (e (j+1)) = -b (i j) := by
        simp [b,bend,e,move]
      rw [dir_swing (u := e j) (sub_ne_zero.mpr (ne _)),a,rot_neg,ih,← mul_assoc,
        add,rot_add,map_mul,mul_comm (conj (rot (t j)))]
  have height (j) : h (j+1) - h j = -(‖e j‖ * Real.sin (t j)) := by
    simp only [h,← Complex.sub_im,← mul_sub,sub_sub_sub_cancel_right,move]
    change (conj (dir (e 0)) * e j).im = _
    nth_rw 1 [← norm_dir_mul (e j)]
    rw [d j,mul_left_comm,mul_left_comm (conj (dir (e 0))),
      unit_cancel (norm_dir _),mul_one,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,
      zero_mul,add_zero,Complex.conj_im,im_rot,mul_neg]
  obtain ⟨j,lt,f⟩ := cyc.exists_pow_eq (mem_univ x) (mem_univ y)
  have sign := below_of_turns h t (fun k => ‖e k‖) N mono (by simp [t])
    turns close (fun _ => norm_nonneg _) height j (by simpa [N] using lt.le)
  rw [base,show h j = (conj (dir (e 0)) * (p y - p x)).im by rw [← f]] at sign
  rw [show p (σ x) - p x = (‖e 0‖ : ℂ) * dir (e 0) by rw [norm_dir_mul];rfl,
    map_mul,Complex.conj_ofReal,mul_assoc,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,
    zero_mul,add_zero]
  exact mul_nonpos_of_nonneg_of_nonpos (norm_nonneg _) sign

end Secant

end
end PolygonDissection.Research.RowGraph
end

section
-- Source: PolygonDissection/Research/RowGraph/Wiring.lean
-- import hoisted: import PolygonDissection.Research.RowGraph.Alternating

/-! # Unoriented row data from intervals and actual local links

No connectedness, global orientation or labelling of paths is assumed.
All breaks, signs and through marks are read at the two coordinates
of successive intervals. Reflections occur in the transport bit.
-/
namespace PolygonDissection.Research.RowGraph
open Equiv Equiv.Perm LeafPairTransport
open scoped Classical BigOperators
noncomputable section

variable {I : Type*}

/-- Half-open coordinates along the individual rows before choosing
the direction in which a boundary circuit will be read. -/
structure Track (I : Type*) where
  next : Perm I
  l : I → ℝ
  r : I → ℝ
  kind : I → Bool

namespace Track
variable (T : Track I)

def gap (i : I) := T.r i ≠ T.l (T.next i)
def len (i : I) := |T.r i - T.l i|
def neg (i : I) : Bit := if T.r i < T.l i then 1 else 0
def mark (i : I) := T.neg i = T.neg (T.next i) ∧ ¬T.gap i

/-- There is one break with an entirely increasing bank, or two
distinct folds with no break. A run of just two matched edges has
already been deleted. -/
structure Ordered (α : ℝ) : Prop where
  size : ∀ i, T.l i ≠ T.r i
  shore : ∀ i, T.kind (T.next i) = T.kind i
  reset : ∀ i, T.gap i → T.r i - T.l (T.next i) = if T.kind i then α else 1
  rim : ∀ i, T.gap i → ∀ j, T.next.SameCycle i j → T.neg j = 0 ∧ (T.gap j → j = i)
  folds : ∀ i, (∀ j, T.next.SameCycle i j → ¬T.gap j) →
    ∃ a b, T.next.SameCycle i a ∧ T.next.SameCycle i b ∧ a ≠ b ∧
      (∀ j, T.next.SameCycle i j → (T.neg j ≠ T.neg (T.next j) ↔ j = a ∨ j = b)) ∧
      ∃ j, T.next.SameCycle i j ∧ T.mark j

/-- Endpoints at link i: the ending port of i and the starting port
of the next interval. -/
def port (i : I) (b : Bool) : I × Bool := (if b then i else T.next i,b)

def node (d : I × Bool) := if d.2 then d.1 else T.next.symm d.1

theorem port_true (i : I) : T.port i true = (i,true) := rfl
theorem port_false (i : I) : T.port i false = (T.next i,false) := rfl

@[simp] theorem at_port (i : I) (b : Bool) : T.node (T.port i b) = i := by
  cases b <;> simp [port,Track.node]

@[simp] theorem port_at (d : I × Bool) : T.port (T.node d) d.2 = d := by
  rcases d with ⟨i,b⟩
  cases b <;> simp [port,Track.node]

theorem port_inj {i j : I} {b c : Bool} (h : T.port i b = T.port j c) :
    i = j ∧ b = c :=
  ⟨by simpa only [at_port] using congrArg T.node h,congrArg Prod.snd h⟩

def across (d : I × Bool) := T.port (T.node d) (!d.2)

@[simp] theorem across_port (i : I) (b : Bool) :
    T.across (T.port i b) = T.port i (!b) := by rw [across,at_port]; rfl

theorem across_inv : Function.Involutive T.across := by
  intro d
  change T.across (T.port (T.node d) (!d.2)) = _
  rw [across_port,Bool.not_not,port_at]

theorem across_ne (d) : T.across d ≠ d :=
  fun e => Bool.not_ne_self _ (congrArg Prod.snd e)

def join (d : I × Bool) := if T.gap (T.node d) then d else T.across d

theorem join_eq (d : I × Bool) : T.join d = d ↔ T.gap (T.node d) := by
  rw [join]
  split
  · exact iff_of_true rfl ‹_›
  exact iff_of_false (T.across_ne _) ‹_›

theorem join_port (i : I) (b : Bool) :
    T.join (T.port i b) = if T.gap i then T.port i b else T.port i (!b) := by
  rw [join,at_port,across_port]

theorem join_inv : Function.Involutive T.join := by
  intro d
  change T.join (if T.gap (T.node d) then d else T.across d) = _
  split
  · exact (T.join_eq _).mpr ‹_›
  rename_i n
  rw [join,if_neg (by rw [across,at_port]; exact n),T.across_inv _]

def bridge (a : Leaf T.join) : Leaf T.join :=
  ⟨T.across a.val,(T.join_eq _).mpr (by rw [across,at_port]; exact (T.join_eq _).mp a.property)⟩

end Track

/-- Pairing intervals is independent of a reading direction on each
row. Both ports of a pair share the same reversal bit. -/
structure Wiring (I : Type*) extends Track I where
  swap : I → I
  flip : I → Bool
  swap_inv : Function.Involutive swap
  swap_ne : ∀ i, swap i ≠ i
  flip_swap : ∀ i, flip (swap i) = flip i
  iso : ∀ i, toTrack.len (swap i) = toTrack.len i

namespace Wiring
variable (W : Wiring I)

def move (d : I × Bool) : I × Bool := (W.swap d.1, xor d.2 (W.flip d.1))

theorem move_inv : Function.Involutive W.move := by
  rintro ⟨i,b⟩
  simp [move,W.swap_inv _,W.flip_swap]

theorem move_ne (d) : W.move d ≠ d := fun e => W.swap_ne _ (congrArg Prod.fst e)

def cut : Cut (I × Bool) where
  move := W.move
  link := W.join
  move_inv := W.move_inv
  link_inv := W.join_inv
  move_free := W.move_ne
  bridge := W.bridge
  bridge_inv _ := Subtype.ext (W.across_inv _)
  bridge_free _ e := W.across_ne _ (congrArg Subtype.val e)

open Finset in
@[to_additive port_sum]
theorem port_product [Fintype I] {M : Type*} [CommMonoid M] (z : I × Bool → M) :
    (∏ d, z d) = ∏ i, z (i,true) * z (W.next i,false) := by
  rw [Fintype.prod_prod_type]
  simp_rw [Fintype.prod_bool]
  rw [prod_mul_distrib,prod_mul_distrib,Equiv.prod_comp W.next (fun i => z (i,false))]

theorem class_step {i} (h : ¬W.gap i) :
    W.cut.cls (W.next i,false) = W.cut.cls (i,true) := by
  have t : W.cut.cls (W.join (W.port i true)) = W.cut.cls (W.port i true) := W.cut.cls_link _
  rw [Track.join_port,if_neg h] at t
  exact t

def Connected := ∀ i j, Relation.EqvGen (fun x y => W.next x = y ∨ W.swap x = y) i j
end Wiring

end
end PolygonDissection.Research.RowGraph
end

section
-- Source: PolygonDissection/AffineSectorTransport.lean
-- Modified for Lean 4.32.2 by the RegularJordan port; upstream 757b4a18, Apache-2.0.
-- import hoisted: import PolygonDissection.RegularClosedFromSectors
-- import hoisted: import Mathlib.Tactic.Ring

open Set
namespace PolygonDissection.AffineSectorTransport

noncomputable section
abbrev Plane := ℝ × ℝ
def det (u v : Plane) : ℝ := u.1*v.2-u.2*v.1

def affine (p u v : Plane) (x : Plane) : Plane :=
  (p.1+x.1*u.1+x.2*v.1, p.2+x.1*u.2+x.2*v.2)

def coordinates (p u v : Plane) (z : Plane) : Plane :=
  (((z.1-p.1)*v.2-(z.2-p.2)*v.1)/det u v,
    (u.1*(z.2-p.2)-u.2*(z.1-p.1))/det u v)

/-- Explicit affine coordinates for any pair of independent plane directions. -/
def chart (p u v : Plane) (h : det u v ≠ 0) : Plane ≃ₜ Plane where
  toFun := affine p u v
  invFun := coordinates p u v
  left_inv := by
    intro x
    apply Prod.ext <;> dsimp [affine, coordinates]
    all_goals field_simp [h]; dsimp [det]; ring
  right_inv := by
    intro z
    apply Prod.ext <;> dsimp [affine, coordinates]
    all_goals field_simp [h]; dsimp [det]; ring
  continuous_toFun := by
    exact ((continuous_const.add (continuous_fst.mul continuous_const)).add
      (continuous_snd.mul continuous_const)).prodMk
      ((continuous_const.add (continuous_fst.mul continuous_const)).add
      (continuous_snd.mul continuous_const))
  continuous_invFun := by
    exact (((continuous_fst.sub continuous_const).mul continuous_const).sub
      ((continuous_snd.sub continuous_const).mul continuous_const)).div_const _ |>.prodMk
      (((continuous_const.mul (continuous_snd.sub continuous_const)).sub
      (continuous_const.mul (continuous_fst.sub continuous_const))).div_const _)

/-- The perpendicular direction supplies coordinates in the collinear case. -/
theorem perpendicular_det_pos (u : Plane) (hu : u ≠ 0) :
    0 < det u (-u.2,u.1) := by
  dsimp [det]
  have hx := sq_nonneg u.1
  have hy := sq_nonneg u.2
  have hn : u.1 ≠ 0 ∨ u.2 ≠ 0 := by
    by_contra h
    push_neg at h
    exact hu (Prod.ext h.1 h.2)
  rcases hn with h | h
  · have := sq_pos_of_ne_zero h
    nlinarith
  · have := sq_pos_of_ne_zero h
    nlinarith

/-- Local two-side data transports along any homeomorphism. -/
theorem transport_two_sides {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (F : X ≃ₜ Y) (Γ : Set X) (p : X)
    (hlocal : ∃ U A B : Set X, IsOpen U ∧ p ∈ U ∧
      IsPreconnected A ∧ IsPreconnected B ∧ U \ Γ = A ∪ B ∧
      U ∩ Γ ⊆ closure A ∧ U ∩ Γ ⊆ closure B) :
    ∃ U A B : Set Y, IsOpen U ∧ F p ∈ U ∧
      IsPreconnected A ∧ IsPreconnected B ∧ U \ (F '' Γ) = A ∪ B ∧
      U ∩ (F '' Γ) ⊆ closure A ∧ U ∩ (F '' Γ) ⊆ closure B := by
  obtain ⟨U,A,B,hU,hp,hA,hB,he,hclA,hclB⟩ := hlocal
  refine ⟨F '' U,F '' A,F '' B,F.isOpen_image.mpr hU,
    mem_image_of_mem F hp,hA.image F F.continuous.continuousOn,
    hB.image F F.continuous.continuousOn,?_,?_,?_⟩
  · rw [← image_diff F.injective, he, image_union]
  · rw [← image_inter F.injective, ← F.image_closure]
    exact image_mono hclA
  · rw [← image_inter F.injective, ← F.image_closure]
    exact image_mono hclB

/-- The collinear opposite-direction case uses upper and lower rectangles. -/
theorem straight_local_sides (P : Set Plane) {r : ℝ} (hr : 0 < r)
    (hchart : LocalSectors.box r ∩ frontier P =
      LocalSectors.box r ∩ {z : Plane | z.2 = 0}) :
    ∃ U A B : Set Plane, IsOpen U ∧ (0,0) ∈ U ∧
      IsPreconnected A ∧ IsPreconnected B ∧ U \ frontier P = A ∪ B ∧
      U ∩ frontier P ⊆ closure A ∧ U ∩ frontier P ⊆ closure B := by
  let A : Set Plane := Ioo (-r) r ×ˢ Ioo 0 r
  let B : Set Plane := Ioo (-r) r ×ˢ Ioo (-r) 0
  refine ⟨LocalSectors.box r,A,B,isOpen_Ioo.prod isOpen_Ioo,?_,
    ((convex_Ioo (𝕜 := ℝ) (-r) r).prod (convex_Ioo 0 r)).isPreconnected,
    ((convex_Ioo (𝕜 := ℝ) (-r) r).prod (convex_Ioo (-r) 0)).isPreconnected,?_,?_,?_⟩
  · constructor <;> constructor <;> dsimp <;> linarith
  · ext z
    have hh : (z ∈ LocalSectors.box r ∧ z ∈ frontier P) ↔
        (z ∈ LocalSectors.box r ∧ z.2 = 0) := Set.ext_iff.mp hchart z
    simp only [mem_diff, LocalSectors.box, mem_prod, mem_Ioo] at hh ⊢
    change ((_ ∧ _) ∧ _) ↔ (_ ∨ _)
    dsimp [A,B]
    simp only [mem_union, mem_prod, mem_Ioo]
    constructor
    · rintro ⟨hz,hn⟩
      have hne : z.2 ≠ 0 := fun h => hn ((hh.mpr ⟨hz,h⟩).2)
      rcases lt_or_gt_of_ne hne with h | h
      · exact Or.inr ⟨hz.1,hz.2.1,h⟩
      · exact Or.inl ⟨hz.1,h,hz.2.2⟩
    · rintro (⟨hx,hy0,hy1⟩ | ⟨hx,hy0,hy1⟩)
      all_goals refine ⟨⟨hx,?_,?_⟩,?_⟩
      all_goals first | linarith | (intro hf; have := (hh.mp ⟨⟨hx,by linarith,by linarith⟩,hf⟩).2; linarith)
  · rw [hchart]
    dsimp [A]
    rw [closure_prod_eq, closure_Ioo (show -r ≠ r by linarith), closure_Ioo (ne_of_lt hr)]
    rintro z ⟨⟨⟨hx0,hx1⟩,⟨hy0,hy1⟩⟩,hz⟩
    constructor <;> constructor <;> dsimp at * <;> linarith
  · rw [hchart]
    dsimp [B]
    rw [closure_prod_eq, closure_Ioo (show -r ≠ r by linarith),
      closure_Ioo (show -r ≠ 0 by linarith)]
    rintro z ⟨⟨⟨hx0,hx1⟩,⟨hy0,hy1⟩⟩,hz⟩
    constructor <;> constructor <;> dsimp at * <;> linarith

theorem affine_edgePoint (p u v a b : Plane) (t : ℝ) :
    affine p u v (GeometricSubdivision.edgePoint a b t) =
      GeometricSubdivision.edgePoint (affine p u v a) (affine p u v b) t := by
  apply Prod.ext <;> dsimp [affine,GeometricSubdivision.edgePoint] <;> ring

theorem affine_image_edge (p u v a b : Plane) :
    affine p u v '' LocalPolygonGeometry.edgeSet a b =
      LocalPolygonGeometry.edgeSet (affine p u v a) (affine p u v b) := by
  ext z
  constructor
  · rintro ⟨x,⟨t,ht,rfl⟩,rfl⟩
    exact ⟨t,ht,(affine_edgePoint p u v a b t).symm⟩
  · rintro ⟨t,ht,rfl⟩
    exact ⟨GeometricSubdivision.edgePoint a b t,⟨t,ht,rfl⟩,
      affine_edgePoint p u v a b t⟩

theorem box_eq_ball (r : ℝ) : LocalSectors.box r = Metric.ball (0 : Plane) r := by
  ext z
  simp [LocalSectors.box,Metric.mem_ball,Prod.dist_eq,Real.dist_eq,Prod.norm_def,Real.norm_eq_abs,abs_lt,max_lt_iff]

theorem standard_segments_in_box {r : ℝ} (_hr : 0 < r) (hr1 : r ≤ 1) :
    LocalSectors.box r ∩
      (LocalPolygonGeometry.edgeSet (0,0) (1,0) ∪
       LocalPolygonGeometry.edgeSet (0,0) (0,1)) =
      LocalSectors.box r ∩ LocalSectors.rays := by
  ext z
  constructor
  · rintro ⟨hz,(⟨t,ht,rfl⟩ | ⟨t,ht,rfl⟩)⟩
    · refine ⟨hz,Or.inr ?_⟩
      simp [GeometricSubdivision.edgePoint,ht.1]
    · refine ⟨hz,Or.inl ?_⟩
      simp [GeometricSubdivision.edgePoint,ht.1]
  · rintro ⟨hz,(⟨hx,hy⟩ | ⟨hy,hx⟩)⟩
    · refine ⟨hz,Or.inr ⟨z.2,⟨hy,?_⟩,?_⟩⟩
      · exact le_trans (le_of_lt hz.2.2) hr1
      · apply Prod.ext <;> simp [GeometricSubdivision.edgePoint,hx]
    · refine ⟨hz,Or.inl ⟨z.1,⟨hx,?_⟩,?_⟩⟩
      · exact le_trans (le_of_lt hz.1.2) hr1
      · apply Prod.ext <;> simp [GeometricSubdivision.edgePoint,hy]

/-- Local side data is obtained from the actual two-segment boundary for any
independent directions. It is transported back to the original plane. -/
theorem independent_segments_local_sides (P : Set Plane) (p u v : Plane)
    (hd : det u v ≠ 0) (N : Set Plane) (hN : IsOpen N) (hpN : p ∈ N)
    (hboundary : N ∩ frontier P = N ∩
      (LocalPolygonGeometry.edgeSet (affine p u v (0,0)) (affine p u v (1,0)) ∪
       LocalPolygonGeometry.edgeSet (affine p u v (0,0)) (affine p u v (0,1)))) :
    ∃ U A B : Set Plane, IsOpen U ∧ p ∈ U ∧
      IsPreconnected A ∧ IsPreconnected B ∧ U \ frontier P = A ∪ B ∧
      U ∩ frontier P ⊆ closure A ∧ U ∩ frontier P ⊆ closure B := by
  let F := chart p u v hd
  have hF0 : F (0,0) = p := by ext <;> simp [F,chart,affine]
  have hpre : IsOpen (F ⁻¹' N) := F.isOpen_preimage.mpr hN
  obtain ⟨ε,hε,hεN⟩ := Metric.isOpen_iff.mp hpre 0 (by change F (0,0) ∈ N; rw [hF0]; exact hpN)
  let r := min ε 1
  have hr : 0 < r := lt_min hε zero_lt_one
  have hr1 : r ≤ 1 := min_le_right _ _
  have hbox : LocalSectors.box r ⊆ F ⁻¹' N := by
    rw [box_eq_ball]
    exact (Metric.ball_subset_ball (min_le_left ε 1)).trans hεN
  have hnorm : LocalSectors.box r ∩ frontier (F ⁻¹' P) =
      LocalSectors.box r ∩ LocalSectors.rays := by
    rw [← standard_segments_in_box hr hr1,← F.preimage_frontier]
    ext z
    have hz : z ∈ LocalSectors.box r → F z ∈ N := fun hz => hbox hz
    apply and_congr_right
    intro hzbox
    have he : F z ∈ frontier P ↔ z ∈
        LocalPolygonGeometry.edgeSet (0,0) (1,0) ∪
        LocalPolygonGeometry.edgeSet (0,0) (0,1) := by
      -- This equivalence is used only within the chosen neighborhood.
      have hn := hz hzbox
      have hh := Set.ext_iff.mp hboundary (F z)
      simp only [mem_inter_iff] at hh
      have himage : F '' (LocalPolygonGeometry.edgeSet (0,0) (1,0) ∪
            LocalPolygonGeometry.edgeSet (0,0) (0,1)) =
            LocalPolygonGeometry.edgeSet (affine p u v (0,0)) (affine p u v (1,0)) ∪
            LocalPolygonGeometry.edgeSet (affine p u v (0,0)) (affine p u v (0,1)) := by
          rw [image_union]
          exact congrArg₂ (· ∪ ·) (affine_image_edge p u v _ _) (affine_image_edge p u v _ _)
      rw [← himage] at hh
      simpa only [hn,true_and,F.injective.mem_set_image] using hh
    exact he
  have hs := LocalSectors.local_sides_of_normalized_boundary (F ⁻¹' P) hr hnorm
  have ht := transport_two_sides F (frontier (F ⁻¹' P)) (0,0) hs
  have hΓ : F '' frontier (F ⁻¹' P) = frontier P := by
    rw [F.image_frontier,Set.image_preimage_eq P F.surjective]
  simpa only [hΓ,hF0] using ht

end
end PolygonDissection.AffineSectorTransport

#print axioms PolygonDissection.AffineSectorTransport.chart

#print axioms PolygonDissection.AffineSectorTransport.perpendicular_det_pos

#print axioms PolygonDissection.AffineSectorTransport.transport_two_sides

#print axioms PolygonDissection.AffineSectorTransport.straight_local_sides

#print axioms PolygonDissection.AffineSectorTransport.affine_edgePoint

#print axioms PolygonDissection.AffineSectorTransport.affine_image_edge

#print axioms PolygonDissection.AffineSectorTransport.box_eq_ball

#print axioms PolygonDissection.AffineSectorTransport.standard_segments_in_box

#print axioms PolygonDissection.AffineSectorTransport.independent_segments_local_sides
end

section
-- Source: PolygonDissection/LeafComponentBalance.lean
-- Modified for Lean 4.32.2 by the RegularJordan port; upstream 757b4a18, Apache-2.0.
-- import hoisted: import Mathlib.Data.Real.Basic
-- import hoisted: import PolygonDissection.LeafVDComponentBase
-- import hoisted: import PolygonDissection.LeafTreeSupport

/-! Degree and signed angle conservation in each actual VD component.
The real angle weight lives on a congruent corner pair (one edge).
The signed sum cancels by incidence, regardless of its real value.
The important-vertex restriction only deletes zero contributions. -/
namespace PolygonDissection.LeafComponentBalance
open scoped BigOperators
open LeafVDComponent
noncomputable section

variable {V E : Type*} [Fintype V] [Fintype E]
variable (u v : E → V)

def demand (w : E → ℝ) (x : V) : ℝ := by
  classical
  exact ∑ e, ((if u e = x then w e else 0) -
    (if v e = x then w e else 0))

theorem demand_sum (w : E → ℝ) : ∑ x, demand u v w x = 0 := by
  classical
  unfold demand
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro e _
  rw [Finset.sum_sub_distrib]
  have hu : (∑ x : V, if u e = x then w e else 0) = w e := by
    rw [Finset.sum_eq_single (u e)]
    · simp
    · intro b _ hb
      simp [Ne.symm hb]
    · simp
  have hv : (∑ x : V, if v e = x then w e else 0) = w e := by
    rw [Finset.sum_eq_single (v e)]
    · simp
    · intro b _ hb
      simp [Ne.symm hb]
    · simp
  rw [hu,hv,sub_self]

theorem degree_excess_sum :
    (∑ x : V, ((LeafTreeSupport.degree u v x : ℤ)-2)) =
      2*(Fintype.card E : ℤ)-2*(Fintype.card V : ℤ) := by
  rw [Finset.sum_sub_distrib]
  have h : (∑ x : V, (LeafTreeSupport.degree u v x : ℤ)) =
      2*(Fintype.card E : ℤ) := by
    exact_mod_cast LeafTreeSupport.degree_sum u v
  rw [h]
  simp [mul_comm]

/-- This is independent of the actual values of the piece angles.
Only signed corner sums and degree excess enter the compact condition. -/
theorem component_equations (r : V)
    (hc : ∀ x, Relation.ReflTransGen (ReducedIncidence.Adj u v) r x)
    (w : E → ℝ) (b : V → ℤ)
    (hb : ∀ x, demand u v w x = (b x : ℝ)) :
    ∃ beta : ℕ, (∑ x, b x) = 0 ∧
      2*(beta : ℤ) = 2+∑ x, ((LeafTreeSupport.degree u v x : ℤ)-2) := by
  classical
  have hn : Fintype.card V ≤ Fintype.card E + 1 :=
    ReducedIncidence.connected_edge_lower_bound (K := ℚ) r u v hc
  refine ⟨Fintype.card E + 1 - Fintype.card V,?_,?_⟩
  · have h := demand_sum u v w
    simp_rw [hb] at h
    exact_mod_cast h
  · rw [degree_excess_sum]
    omega

/-- Deleting zero entries from a finite component preserves both
balance and degree excess. This handles ordinary (2,0) vertices
without contracting an actual VD edge or reconstructing paths. -/
theorem sum_on_important {B : Type*} [Fintype B]
    (ι : B → V) (hι : Function.Injective ι) (g : V → ℤ)
    (hz : ∀ x, (¬ ∃ b, ι b = x) → g x = 0) :
    ∑ b, g (ι b) = ∑ x, g x := by
  classical
  let T := (Finset.univ : Finset B).image ι
  have hi : (∑ x ∈ T, g x) = ∑ b, g (ι b) := by
    unfold T
    apply Finset.sum_image
    intro a _ b _ h
    exact hι h
  rw [← hi]
  apply Finset.sum_subset (Finset.subset_univ T)
  intro x _ hx
  apply hz x
  rintro ⟨b,rfl⟩
  exact hx (Finset.mem_image.mpr ⟨b,Finset.mem_univ _,rfl⟩)

theorem compressed_equations {B : Type*} [Fintype B]
    (ι : B → V) (hι : Function.Injective ι)
    (w : E → ℝ) (b : V → ℤ)
    (hb : ∀ x, demand u v w x = (b x : ℝ))
    (hzero : ∀ x, (¬ ∃ z, ι z = x) →
      b x = 0 ∧ LeafTreeSupport.degree u v x = 2)
    (r : V) (hc : ∀ x, Relation.ReflTransGen (ReducedIncidence.Adj u v) r x) :
    (∑ z, b (ι z)) = 0 ∧
    2*((Fintype.card E + 1 - Fintype.card V : ℕ) : ℤ) =
      2+∑ z, ((LeafTreeSupport.degree u v (ι z) : ℤ)-2) := by
  classical
  have hn := ReducedIncidence.connected_edge_lower_bound (K := ℚ) r u v hc
  have hbal := demand_sum u v w
  simp_rw [hb] at hbal
  have hz : (∑ x, b x) = 0 := by exact_mod_cast hbal
  constructor
  · rw [sum_on_important ι hι b (fun x hx => (hzero x hx).1),hz]
  · rw [sum_on_important ι hι (fun x => (LeafTreeSupport.degree u v x : ℤ)-2)
      (fun x hx => by (try dsimp only); rw [(hzero x hx).2]; decide),degree_excess_sum]
    omega

/-- Corner divisibility is a consequence of one balance equation.
Other vertex contributions are integer multiples of 6. -/
theorem corner_counts (t s : ℕ) (k : ℤ)
    (ht : t ≤ 3) (h : 2*(t : ℤ)-3*(s : ℤ)+6*k = 0) :
    (t = 0 ∨ t = 3) ∧ s % 2 = 0 := by omega

end
end PolygonDissection.LeafComponentBalance
end

section
-- Source: PolygonDissection/LeafSupportRank.lean
-- import hoisted: import PolygonDissection.LeafTreeSupport

/-! The ambient tree's reduced incidence injectivity descends to
every nonempty edge support. Choose the deleted ambient root inside
the support, so no full-boundary or cycle reconstruction is needed. -/
namespace PolygonDissection.LeafSupportRank
open scoped BigOperators
open ReducedIncidence
noncomputable section

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
variable (u v : E → V) (S : Finset E)

def vertices : Finset V := S.image u ∪ S.image v

abbrev SE := {e : E // e ∈ S}
abbrev SV := {x : V // x ∈ vertices u v S}

def src (e : SE S) : SV u v S :=
  ⟨u e.val,Finset.mem_union_left _ (Finset.mem_image.mpr ⟨e.val,e.property,rfl⟩)⟩

def dst (e : SE S) : SV u v S :=
  ⟨v e.val,Finset.mem_union_right _ (Finset.mem_image.mpr ⟨e.val,e.property,rfl⟩)⟩

def extend (x : SE S → ℚ) (e : E) : ℚ :=
  if he : e ∈ S then x ⟨e,he⟩ else 0

theorem extend_injective : Function.Injective (extend S) := by
  intro x y h
  funext e
  have he := congrFun h e.val
  simpa [extend,e.property] using he

theorem incident_support (z : SV u v S) :
    ∃ e : SE S, LeafTreeSupport.incident (src u v S) (dst u v S) z e := by
  rcases Finset.mem_union.mp z.property with h | h
  · obtain ⟨e,he,hz⟩ := Finset.mem_image.mp h
    exact ⟨⟨e,he⟩,Or.inl (Subtype.ext hz)⟩
  · obtain ⟨e,he,hz⟩ := Finset.mem_image.mp h
    exact ⟨⟨e,he⟩,Or.inr (Subtype.ext hz)⟩

theorem boundary_extend_inside (r : SV u v S)
    (x : SE S → ℚ) (z : {z : SV u v S // z ≠ r}) :
    boundary (K := ℚ) r.val u v (extend S x)
      ⟨z.val.val,fun h => z.property (Subtype.ext h)⟩ =
    boundary (K := ℚ) r (src u v S) (dst u v S) x z := by
  rw [boundary_apply,boundary_apply]
  calc
    _ = ∑ e ∈ S, extend S x e *
        ((if v e = z.val.val then 1 else 0) -
         (if u e = z.val.val then 1 else 0)) := by
      symm
      apply Finset.sum_subset (Finset.subset_univ S)
      intro e _ he
      simp [extend,he]
    _ = _ := by
      rw [← Finset.sum_attach]
      have hattach : S.attach = (Finset.univ : Finset (SE S)) :=
        Finset.eq_univ_of_forall (fun e => Finset.mem_attach S e)
      rw [hattach]
      apply Finset.sum_congr rfl
      intro e _
      simp [extend,e.property,src,dst,Subtype.ext_iff]

theorem boundary_extend_outside (r : SV u v S)
    (x : SE S → ℚ) (z : {z : V // z ≠ r.val})
    (hz : z.val ∉ vertices u v S) :
    boundary (K := ℚ) r.val u v (extend S x) z = 0 := by
  rw [boundary_apply]
  apply Finset.sum_eq_zero
  intro e _
  by_cases he : e ∈ S
  · have hu : u e ≠ z.val := by
      intro h
      apply hz
      rw [← h]
      exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨e,he,rfl⟩)
    have hv : v e ≠ z.val := by
      intro h
      apply hz
      rw [← h]
      exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨e,he,rfl⟩)
    simp [hu,hv]
  · simp [extend,he]

theorem support_boundary_injective (r : SV u v S)
    (hinj : Function.Injective (boundary (K := ℚ) r.val u v)) :
    Function.Injective (boundary (K := ℚ) r (src u v S) (dst u v S)) := by
  intro x y hxy
  apply extend_injective S
  apply hinj
  funext z
  by_cases hz : z.val ∈ vertices u v S
  · let z' : {z : SV u v S // z ≠ r} :=
      ⟨⟨z.val,hz⟩,fun h => z.property (congrArg Subtype.val h)⟩
    exact (boundary_extend_inside u v S r x z').trans
      ((congrFun hxy z').trans (boundary_extend_inside u v S r y z').symm)
  · rw [boundary_extend_outside u v S r x z hz,
      boundary_extend_outside u v S r y z hz]

theorem support_count (r : SV u v S)
    (hinj : Function.Injective (boundary (K := ℚ) r.val u v)) :
    Fintype.card (SE S) + 1 ≤ Fintype.card (SV u v S) := by
  let B := boundary (K := ℚ) r (src u v S) (dst u v S)
  have hb : Function.Injective B := support_boundary_injective u v S r hinj
  have h := B.finrank_range_add_finrank_ker
  rw [LinearMap.ker_eq_bot.mpr hb,finrank_bot,add_zero,
    Module.finrank_fintype_fun_eq_card] at h
  have hl := Submodule.finrank_mono
    (show LinearMap.range B ≤ ⊤ from le_top)
  rw [h,finrank_top,Module.finrank_fintype_fun_eq_card] at hl
  have hc := root_card r
  omega

/-- A connected component of rank zero has injective reduced
incidence for every root. The only count is |E|+1=|V|. -/
theorem ambient_tree_injective (r : V)
    (hconn : ∀ x, Relation.ReflTransGen (Adj u v) r x)
    (htree : Fintype.card E + 1 = Fintype.card V) :
    Function.Injective (boundary (K := ℚ) r u v) := by
  have h := kernel_dimension (K := ℚ) r u v hconn
  have hc := root_card r
  have hz : Module.finrank ℚ (LinearMap.ker (boundary (K := ℚ) r u v)) = 0 := by
    omega
  exact LinearMap.ker_eq_bot.mp (Submodule.finrank_eq_zero.mp hz)

theorem support_two_degree_one (r : SV u v S)
    (hconn : ∀ x, Relation.ReflTransGen (Adj u v) r.val x)
    (htree : Fintype.card E + 1 = Fintype.card V) :
    ∃ x y : SV u v S, x ≠ y ∧
      LeafTreeSupport.degree (src u v S) (dst u v S) x = 1 ∧
      LeafTreeSupport.degree (src u v S) (dst u v S) y = 1 := by
  exact LeafTreeSupport.two_degree_one (src u v S) (dst u v S)
    (Fintype.card_pos_iff.mpr ⟨r⟩)
    (support_count u v S r (ambient_tree_injective u v r.val hconn htree))
    (incident_support u v S)

end
end PolygonDissection.LeafSupportRank
end

section
-- Source: PolygonDissection/LeafTrueEdges.lean
-- import hoisted: import PolygonDissection.LeafRigidCorners
-- import hoisted: import PolygonDissection.LeafComponentCount

/-! True-edge transport and complete-overlap involution.
The occurrence type is supplied by the common raw witness; no numbering
or new finite semantics is introduced. Unbuilt draft. -/
namespace PolygonDissection.LeafTrueEdges
open ProblemStatement ProblemNormalization LeafRigidCorners Set
noncomputable section

/-- Intrinsic unordered true-edge criterion. The equivalence with consecutive
true corners of the existing raw face remains a geometric obligation. -/
def trueEdge (P : Set Plane) (a b : Plane) : Prop :=
  a ≠ b ∧ trueCorner P a ∧ trueCorner P b ∧
    segment ℝ a b ⊆ frontier P ∧
    ∀ x ∈ segment ℝ a b, trueCorner P x → x = a ∨ x = b

theorem trueEdge_image_iff (f : RigidMotion) (P : Set Plane) (a b : Plane) :
    trueEdge (f.toEquiv '' P) (f.toEquiv a) (f.toEquiv b) ↔ trueEdge P a b := by
  let H := scaleHomeomorph f.toEquiv 1 one_ne_zero (rigid_scale f)
  have hs := image_segment_of_scaleLaw f.toEquiv 1 (rigid_scale f) a b
  have hf : f.toEquiv '' frontier P = frontier (f.toEquiv '' P) :=
    H.image_frontier P
  constructor
  · rintro ⟨hn,ha,hb,hsub,hend⟩
    refine ⟨fun h => hn (congrArg f.toEquiv h),
      (trueCorner_image_iff f P a).mp ha,
      (trueCorner_image_iff f P b).mp hb, ?_, ?_⟩
    · intro x hx
      have hx' : f.toEquiv x ∈ segment ℝ (f.toEquiv a) (f.toEquiv b) :=
        hs ▸ (show f.toEquiv x ∈ f.toEquiv '' segment ℝ a b from ⟨x,hx,rfl⟩)
      have h := hsub hx'
      rw [← hf] at h
      exact f.toEquiv.injective.mem_set_image.mp h
    · intro x hx hc
      have hx' : f.toEquiv x ∈ segment ℝ (f.toEquiv a) (f.toEquiv b) :=
        hs ▸ (show f.toEquiv x ∈ f.toEquiv '' segment ℝ a b from ⟨x,hx,rfl⟩)
      rcases hend _ hx' ((trueCorner_image_iff f P x).mpr hc) with h | h
      · exact Or.inl (f.toEquiv.injective h)
      · exact Or.inr (f.toEquiv.injective h)
  · rintro ⟨hn,ha,hb,hsub,hend⟩
    refine ⟨fun h => hn (f.toEquiv.injective h),
      (trueCorner_image_iff f P a).mpr ha,
      (trueCorner_image_iff f P b).mpr hb, ?_, ?_⟩
    · intro y hy
      rw [← hs] at hy
      obtain ⟨x,hx,rfl⟩ := hy
      rw [← hf]
      exact ⟨x,hsub hx,rfl⟩
    · intro y hy hc
      rw [← hs] at hy
      obtain ⟨x,hx,rfl⟩ := hy
      rcases hend x hx ((trueCorner_image_iff f P x).mp hc) with h | h
      · exact Or.inl (congrArg f.toEquiv h)
      · exact Or.inr (congrArg f.toEquiv h)

section Overlap
variable {E X L : Type*}
variable (p q : E → X) (placement : E → L)

/-- Oriented true edges with opposite endpoints in the same placement.
The local two-side law must prove uniqueness of such an occurrence. -/
def opposite (a b : E) : Prop :=
  placement a = placement b ∧ p a = q b ∧ q a = p b

theorem opposite_symm {a b : E} (h : opposite p q placement a b) :
    opposite p q placement b a :=
  ⟨h.1.symm,h.2.2.symm,h.2.1.symm⟩

theorem opposite_ne (hne : ∀ a, p a ≠ q a) {a b : E}
    (h : opposite p q placement a b) : a ≠ b := by
  intro he
  subst b
  exact hne a h.2.1

/-- Partial matching from actual endpoint equality. Unmatched edges are
fixed. The only uniqueness obligation is local, not a graph condition. -/
def overlap (a : E) : E := by
  classical
  exact if h : ∃ b, opposite p q placement a b then Classical.choose h else a

theorem overlap_of_opposite
    (hu : ∀ a b c, opposite p q placement a b →
      opposite p q placement a c → b = c)
    {a b : E} (h : opposite p q placement a b) :
    overlap p q placement a = b := by
  classical
  unfold overlap
  rw [dif_pos (show ∃ c, opposite p q placement a c from ⟨b,h⟩)]
  exact hu a _ b (Classical.choose_spec _) h

theorem overlap_involutive
    (hu : ∀ a b c, opposite p q placement a b →
      opposite p q placement a c → b = c) :
    Function.Involutive (overlap p q placement) := by
  intro a
  classical
  by_cases h : ∃ b, opposite p q placement a b
  · obtain ⟨b,hb⟩ := h
    rw [overlap_of_opposite p q placement hu hb,
      overlap_of_opposite p q placement hu (opposite_symm p q placement hb)]
  · have he : overlap p q placement a = a := by
      unfold overlap
      rw [dif_neg h]
    rw [he,he]

theorem overlap_fixed_iff (hne : ∀ a, p a ≠ q a)
    (hu : ∀ a b c, opposite p q placement a b →
      opposite p q placement a c → b = c) (a : E) :
    overlap p q placement a = a ↔ ¬ ∃ b, opposite p q placement a b := by
  classical
  constructor
  · intro he h
    obtain ⟨b,hb⟩ := h
    exact opposite_ne p q placement hne hb
      (he.symm.trans (overlap_of_opposite p q placement hu hb))
  · intro h
    unfold overlap
    rw [dif_neg h]

end Overlap
end
end PolygonDissection.LeafTrueEdges
end

section
-- Source: PolygonDissection/Research/LeafTransport/SlotWords.lean
-- import hoisted: import PolygonDissection.Research.LeafTransport.Words
-- import hoisted: import PolygonDissection.LeafSlotPairing

/-! # Both ends of a true edge read the same sequence of edge occurrences -/
namespace PolygonDissection.Research.LeafTransport
open AlternatingLeaf LeafPairTransport LeafSlotPairing
section
variable {D E : Type*} (C I : D → D) (C' I' : E → E) (π : D → E)
    (hc : ∀ d, π (C d) = C' (π d)) (hi : ∀ d, π (I d) = I' (π d))

include hc hi in
theorem map_alt (d : D) (n : ℕ) : π (alt C I d n) = alt C' I' (π d) n := by
  induction n with
  | zero => rfl
  | succ n ih => by_cases h : n % 2 = 0 <;> simp [alt,h,hc,hi,ih]

include hc hi in
theorem map_crossings (d : D) (n : ℕ) :
    (crossings C I d n).map π = crossings C' I' (π d) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    by_cases h : n % 2 = 0 <;> simp [crossings,h, ih,map_alt C I C' I' π hc hi]

include hc hi in
theorem map_hit [Finite D] [Finite E] (hC : Function.Involutive C) (hI : Function.Involutive I)
    (hC' : Function.Involutive C') (hI' : Function.Involutive I')
    (hf : ∀ d, I d = d ↔ I' (π d) = π d) (d : Leaf I) :
    hit C I hC hI d.val d.property =
      hit C' I' hC' hI' (π d.val) ((hf _).mp d.property) := by
  have eqAt (n : ℕ) :
      I (alt C I d.val n) = alt C I d.val n ↔
      I' (alt C' I' (π d.val) n) = alt C' I' (π d.val) n := by
    simpa only [map_alt C I C' I' π hc hi] using hf (alt C I d.val n)
  have h := hit_spec C I hC hI d.val d.property
  have h' := hit_spec C' I' hC' hI' (π d.val) ((hf _).mp d.property)
  apply le_antisymm <;> apply le_of_not_gt <;> intro hlt
  · exact hit_min C I hC hI _ _ hlt h'.1 ((eqAt _).mpr h'.2)
  · exact hit_min C' I' hC' hI' _ _ hlt h.1 ((eqAt _).mp h.2)

end
/-- Before geometric elimination, both endpoint bits give the same entire
base itinerary. The bit still belongs to each slot in the unprojected word. -/
theorem slot_crossings [Finite X] (C I : X → X) (rev : X → Bool)
    (hC : Function.Involutive C) (hI : Function.Involutive I)
    (hr : ∀ x, rev (C x) = rev x) (a : Leaf I) (b : Bool) :
    let L := lift C rev
    let K := lift I (exactReverse I)
    let hL := lift_involutive C rev hC hr
    let hK := lift_involutive I (exactReverse I) hI (exactReverse_invariant I hI)
    let d := (a.val,b)
    (crossings L K d (hit L K hL hK d ((exactLift_fixed I d).mpr a.property))).map Prod.fst =
      crossings C I a.val (hit C I hC hI a.val a.property) := by
  dsimp only
  rw [map_crossings _ _ C I Prod.fst (fun _ => rfl) (fun _ => rfl)]
  congr 1
  exact map_hit _ _ C I Prod.fst (fun _ => rfl) (fun _ => rfl) _ _ _ _ (exactLift_fixed I)
    ⟨(a.val,b),(exactLift_fixed I _).mpr a.property⟩
end PolygonDissection.Research.LeafTransport
end

section
-- Source: PolygonDissection/Research/RowGraph/Bands.lean
-- import hoisted: import PolygonDissection.Research.RowGraph.Wiring

/-! # The two occurrences of a band, their rows and their common length -/
namespace PolygonDissection.Research.RowGraph
open Equiv Equiv.Perm LeafPairTransport
open scoped Classical BigOperators
noncomputable section


abbrev Cycles {I : Type*} (σ : Perm I) := Quotient (SameCycle.setoid σ)
def cycle {I : Type*} (σ : Perm I) : I → Cycles σ := Quotient.mk _

theorem cycle_eq {I : Type*} (σ : Perm I) (i j) :
    cycle σ i = cycle σ j ↔ σ.SameCycle i j := Quotient.eq

theorem cycle_iff {I : Type*} [Finite I] (σ : Perm I) (i j) :
    cycle σ i = cycle σ j ↔ Relation.EqvGen (fun x y => σ x = y) i j := by
  rw [cycle_eq]
  constructor
  · intro s
    exact along_cycle s (P := Relation.EqvGen (fun x y => σ x = y) i) (.refl _)
      (fun k _ h => .trans _ _ _ h (.rel _ _ rfl))
  intro e
  induction e with
  | rel x y h => rw [← h]; exact sameCycle_apply_right.mpr .rfl
  | refl => exact .rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih jh => exact ih.trans jh

/-- Number a component's matched pairs, remembering their two distinct
occurrences. -/
structure Bands {I : Type*} (W : Wiring I) (E : Type*) where
  pos : Occ E ≃ I
  pair : ∀ i, pos (mate i) = W.swap (pos i)

universe u

theorem Wiring.number {I : Type u} [Finite I] (W : Wiring I) :
    ∃ E : Type u, Finite E ∧ Nonempty (Bands W E) := by
  obtain ⟨E,fin,g,eq⟩ := enumerate W.swap W.swap_inv W.swap_ne
  exact ⟨E,fin,⟨⟨g,eq⟩⟩⟩

namespace Bands
variable {I E : Type*} [Finite I] {W : Wiring I} (g : Bands W E)

def row (i : Occ E) := cycle W.next (g.pos i)

variable {α : ℝ}

def length (e : E) := W.len (g.pos (e,false))

omit [Finite I] in
theorem length_eq (i : Occ E) : W.len (g.pos i) = g.length i.1 := by
  rcases i with ⟨e,b⟩
  cases b
  · rfl
  change W.len (g.pos (mate (e,false))) = _
  rw [g.pair,W.iso]; rfl

omit [Finite I] in
theorem length_pos (e : E) (o : W.Ordered α) : 0 < g.length e :=
  abs_pos.mpr (sub_ne_zero.mpr (o.size _).symm)

end Bands

end
end PolygonDissection.Research.RowGraph
end

section
-- Source: PolygonDissection/Research/RowGraph/Subtrack.lean
-- Modified for Lean 4.32.2 by the RegularJordan port; upstream 757b4a18, Apache-2.0.
-- import hoisted: import PolygonDissection.Research.RowGraph.Wiring

/-! # Restriction to complete rows and disjoint union of shores -/
namespace PolygonDissection.Research.RowGraph
open Equiv Equiv.Perm LeafPairTransport
open scoped Classical BigOperators
noncomputable section

variable {I : Type*}

variable {J : Type*} {σ : Perm I} {τ : Perm J} {f : I → J}

theorem send_cycle [Finite I] (step : ∀ x, f (σ x) = τ (f x))
    {x y : I} (s : σ.SameCycle x y) : τ.SameCycle (f x) (f y) :=
  along_cycle s (P := fun z => τ.SameCycle (f x) (f z)) .rfl
    (fun i _ h => by (try dsimp only); rw [step]; exact sameCycle_apply_right.mpr h)

theorem lift_cycle [Finite J] (step : ∀ x, f (σ x) = τ (f x))
    {x : I} {y : J} (s : τ.SameCycle (f x) y) : ∃ z, σ.SameCycle x z ∧ f z = y := by
  apply along_cycle s (P := fun j => ∃ z, σ.SameCycle x z ∧ f z = j) ⟨x,.rfl,rfl⟩
  rintro _ _ ⟨z,sz,rfl⟩
  exact ⟨σ z,sameCycle_apply_right.mpr sz,step _⟩

namespace Track
variable {T : Track I} {U : Track J} {α : ℝ}

/-- Inclusion of entire rows preserving measured coordinates. -/
structure Embeds (T : Track I) (U : Track J) (f : I → J) : Prop where
  inj : Function.Injective f
  step : ∀ i, f (T.next i) = U.next (f i)
  left : ∀ i, U.l (f i) = T.l i
  right : ∀ i, U.r (f i) = T.r i
  kind : ∀ i, U.kind (f i) = T.kind i

/-- The hypotheses of Ordered at a single basepoint. -/
def AtRow (T : Track I) (α : ℝ) (i : I) : Prop :=
  T.l i ≠ T.r i ∧ T.kind (T.next i) = T.kind i ∧
  (T.gap i → T.r i - T.l (T.next i) = if T.kind i then α else 1) ∧
  (T.gap i → ∀ j, T.next.SameCycle i j → T.neg j = 0 ∧ (T.gap j → j = i)) ∧
  ((∀ j, T.next.SameCycle i j → ¬T.gap j) →
    ∃ a b, T.next.SameCycle i a ∧ T.next.SameCycle i b ∧ a ≠ b ∧
      (∀ j, T.next.SameCycle i j → (T.neg j ≠ T.neg (T.next j) ↔ j = a ∨ j = b)) ∧
      ∃ j, T.next.SameCycle i j ∧ T.mark j)

theorem ordered_iff : T.Ordered α ↔ ∀ i, T.AtRow α i := by
  exact ⟨fun h i => ⟨h.size i,h.shore i,h.reset i,h.rim i,h.folds i⟩,
    fun h => ⟨fun i => (h i).1,fun i => (h i).2.1,fun i => (h i).2.2.1,
      fun i => (h i).2.2.2.1,fun i => (h i).2.2.2.2⟩⟩

namespace Embeds
variable (e : Embeds T U f)
include e

theorem len (i) : U.len (f i) = T.len i := by rw [Track.len,e.left,e.right]; rfl
theorem gap (i) : U.gap (f i) ↔ T.gap i := by rw [Track.gap,← e.step,e.left,e.right]; rfl
theorem neg (i) : U.neg (f i) = T.neg i := by rw [Track.neg,e.right,e.left]; rfl
theorem mark (i) : U.mark (f i) ↔ T.mark i := by
  rw [Track.mark,← e.step,e.neg,e.neg,e.gap]; rfl

variable [Finite I] [Finite J]

theorem cycle (i j) : U.next.SameCycle (f i) (f j) ↔ T.next.SameCycle i j := by
  refine ⟨fun h => ?_,send_cycle e.step⟩
  obtain ⟨k,hk,eq⟩ := lift_cycle e.step h
  exact e.inj eq ▸ hk

theorem all {i : I} (P : J → Prop) :
    (∀ y, U.next.SameCycle (f i) y → P y) ↔ (∀ x, T.next.SameCycle i x → P (f x)) := by
  refine ⟨fun h x hx => h _ ((e.cycle _ _).mpr hx),fun h y hy => ?_⟩
  obtain ⟨x,hx,rfl⟩ := lift_cycle e.step hy
  exact h x hx

theorem some {i : I} (P : J → Prop) :
    (∃ y, U.next.SameCycle (f i) y ∧ P y) ↔ (∃ x, T.next.SameCycle i x ∧ P (f x)) := by
  refine ⟨?_,fun ⟨x,hx,h⟩ => ⟨_,(e.cycle _ _).mpr hx,h⟩⟩
  rintro ⟨y,hy,h⟩
  obtain ⟨x,hx,rfl⟩ := lift_cycle e.step hy
  exact ⟨_,hx,h⟩

theorem local_order (i : I) : U.AtRow α (f i) ↔ T.AtRow α i := by
  simp only [AtRow,← e.step,e.kind,e.left,e.right,e.gap]
  refine and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ =>
    and_congr ?_ ?_
  · rw [e.all]
    simp only [e.neg,e.gap,e.inj.eq_iff]
  rw [e.all]
  simp only [e.gap]
  apply imp_congr_right
  intro _
  constructor
  · rintro ⟨a,b,sa,sb,ne,flip,m⟩
    obtain ⟨x,hx,rfl⟩ := lift_cycle e.step sa
    obtain ⟨y,hy,rfl⟩ := lift_cycle e.step sb
    rw [e.all] at flip
    rw [e.some] at m
    simp only [← e.step,e.neg,e.inj.eq_iff] at flip
    simp only [e.mark] at m
    exact ⟨x,y,hx,hy,fun c => ne (congrArg f c),flip,m⟩
  rintro ⟨x,y,hx,hy,ne,flip,m⟩
  refine ⟨f x,f y,send_cycle e.step hx,send_cycle e.step hy,e.inj.ne ne,?_,?_⟩
  · rw [e.all]
    simpa only [← e.step,e.neg,e.inj.eq_iff] using flip
  rw [e.some]
  simpa only [e.mark] using m

theorem ordered (h : U.Ordered α) : T.Ordered α :=
  ordered_iff.mpr (fun i => (e.local_order i).mp (ordered_iff.mp h _))

end Embeds

def sum (T : Track I) (U : Track J) : Track (I ⊕ J) where
  next := Equiv.sumCongr T.next U.next
  l := Sum.elim T.l U.l
  r := Sum.elim T.r U.r
  kind := Sum.elim T.kind U.kind

theorem inl (T : Track I) (U : Track J) : Embeds T (T.sum U) Sum.inl :=
  ⟨Sum.inl_injective,fun _ => rfl,fun _ => rfl,fun _ => rfl,fun _ => rfl⟩

theorem inr (T : Track I) (U : Track J) : Embeds U (T.sum U) Sum.inr :=
  ⟨Sum.inr_injective,fun _ => rfl,fun _ => rfl,fun _ => rfl,fun _ => rfl⟩

theorem ordered_sum [Finite I] [Finite J] (t : T.Ordered α) (u : U.Ordered α) :
    (T.sum U).Ordered α := by
  apply ordered_iff.mpr
  rintro (i|j)
  · exact ((T.inl U).local_order i).mpr (ordered_iff.mp t _)
  exact ((T.inr U).local_order j).mpr (ordered_iff.mp u _)

end Track

end
end PolygonDissection.Research.RowGraph
end

section
-- Source: PolygonDissection/Research/RowGraph/WalkData.lean
-- Modified for Lean 4.32.2 by the RegularJordan port; upstream 757b4a18, Apache-2.0.
-- import hoisted: import PolygonDissection.Research.RowGraph.Wiring

/-! # Intrinsic path statistics

Both projections use the same unoriented path classes. A crossing
has weight one, an odd return or odd closed circuit has weight two.
These are twice the units in the row estimate. A closed circuit with
even mark count will be treated separately.
-/
namespace PolygonDissection.Research.RowGraph
open Equiv Equiv.Perm LeafPairTransport
open scoped Classical BigOperators
noncomputable section


open Finset

section
variable {X Y Z : Type*} [Fintype X] (f : X → Y)

/-- Sum a statistic over one fibre of a finite map. -/
def fibre (v : X → ℕ) (y : Y) := ∑ x ∈ univ.filter (fun x => f x = y), v x

theorem sum_fibre [Fintype Y] (v : X → ℕ) : ∑ y, fibre f v y = ∑ x, v x :=
  sum_fiberwise _ _ _

theorem fibre_comp [Fintype Y] (g : Y → Z) (v : X → ℕ) (z : Z) :
    fibre g (fibre f v) z = fibre (g ∘ f) v z := by
  conv_rhs =>
    unfold fibre
    rw [sum_filter,← sum_fibre f]
  rw [fibre,sum_filter]
  apply sum_congr rfl
  intro y _
  by_cases hy : g y = z
  · rw [if_pos hy]
    apply sum_congr rfl
    intro x hx
    simp only [Function.comp_apply,(mem_filter.mp hx).2,if_pos hy]
  rw [if_neg hy]
  symm
  apply sum_eq_zero
  intro x hx
  simp only [Function.comp_apply,(mem_filter.mp hx).2,if_neg hy]

theorem in_fibre {x : X} {y : Y} (v : X → ℕ) (hx : f x = y) : v x ≤ fibre f v y :=
  single_le_sum (f := v) (fun _ _ => Nat.zero_le _) (mem_filter.mpr ⟨mem_univ _,hx⟩)

theorem fibre_pos {y : Y} (v : X → ℕ) :
    0 < fibre f v y ↔ ∃ x, f x = y ∧ 0 < v x := by
  constructor
  · intro pos
    by_contra! none
    exact (Nat.ne_of_gt pos) (sum_eq_zero (fun x hx =>
      Nat.eq_zero_of_le_zero (none x (mem_filter.mp hx).2)))
  rintro ⟨x,e,h⟩
  exact h.trans_le (in_fibre f v e)

theorem fibre_mod {n : ℕ} {v w : X → ℕ} {y : Y}
    (e : ∀ x, f x = y → v x % n = w x % n) :
    fibre f v y % n = fibre f w y % n := by
  suffices ∀ s : Finset X, (∀ x ∈ s, f x = y) →
      (∑ x ∈ s, v x) ≡ (∑ x ∈ s, w x) [MOD n] from
    this _ (fun _ h => (mem_filter.mp h).2)
  intro s
  induction s using Finset.induction_on with
  | empty => simp [Nat.ModEq]
  | @insert a s h ih =>
    intro ok
    rw [sum_insert h,sum_insert h]
    exact Nat.ModEq.add (e a (ok _ (mem_insert_self _ _))) (ih (fun x hx =>
      ok x (mem_insert_of_mem hx)))
end

/-- End counts and real straight junctions of a path or a closed circuit. -/
structure WalkData where
  visits : Bool → ℕ
  marks : ℕ

namespace WalkData
variable (d : WalkData)

def Closed := d.visits false = 0 ∧ d.visits true = 0
def Mixed := 0 < d.visits false ∧ 0 < d.visits true
def crosses := if d.Mixed then 1 else 0
def odd := if d.Mixed then 0 else d.marks % 2
def charge := d.crosses + 2 * d.odd

theorem parity (h : d.Closed ∨ d.visits false + d.visits true = 2) :
    d.visits false % 2 = d.crosses % 2 := by
  unfold crosses Mixed
  unfold Closed at h
  split <;> omega

theorem odd_eq (h : d.crosses = 0) : d.odd = d.marks % 2 := by
  simp [crosses] at h
  exact if_neg h

end WalkData

namespace Wiring
variable {I : Type*} [Fintype I] (W : Wiring I)

def record (c : W.cut.Class) : WalkData where
  visits k := fibre W.cut.cls (fun d => if W.join d = d ∧ W.kind d.1 = k then 1 else 0) c
  marks := fibre (fun i => W.cut.cls (i,true)) (fun i => if W.mark i then 1 else 0) c

theorem visit_iff (c : W.cut.Class) (k : Bool) :
    0 < (W.record c).visits k ↔ ∃ d, W.cut.cls d = c ∧ W.join d = d ∧ W.kind d.1 = k := by
  rw [record,fibre_pos]
  apply exists_congr
  intro d
  apply and_congr_right
  intro _
  split <;> simp_all

theorem is_closed (c : W.cut.Class) :
    (W.record c).Closed ↔ ∀ d, W.cut.cls d = c → W.join d ≠ d := by
  have zero (x : ℕ) : x = 0 ↔ ¬0 < x := by omega
  simp only [WalkData.Closed,zero,W.visit_iff,not_exists,not_and]
  constructor
  · rintro ⟨a,b⟩ d e hd
    cases h : W.kind d.1
    · exact a d e hd h
    exact b d e hd h
  intro no
  exact ⟨fun d e j _ => no d e j,fun d e j _ => no d e j⟩

/-- A match joined locally at the very same ports is a
two-step closed circuit, independently of the row ordering. -/
theorem paired_closed {d} (h : W.join d = W.move d) :
    (W.record (W.cut.cls d)).Closed := by
  let p (x) := W.join x = W.move x
  have e (x) : p (W.move x) = p x := by
    unfold p
    rw [W.move_inv,W.join_inv.eq_iff]
    exact propext eq_comm
  have f (x) : p (W.join x) = p x := by
    unfold p
    rw [W.join_inv,← W.move_inv.eq_iff]
    exact propext eq_comm
  rw [W.is_closed]
  intro x hx j
  have q : p x = p d := (reach_invariant _ _ p e f ((W.cut.cls_eq _ _).mp hx)).symm
  exact W.move_ne x ((show p x from q.symm ▸ (show p d from h)).symm.trans j)

/-- The two fixed ports of an open path, counted with their actual
shores. A path from a corner to itself still has two distinct ends. -/
theorem visits_pair (a : Leaf W.join) (k : Bool) :
    (W.record (W.cut.cls a.val)).visits k =
      (if W.kind a.val.1 = k then 1 else 0) +
      (if W.kind (W.cut.other a).val.1 = k then 1 else 0) := by
  let b := W.cut.other a
  have ne : b.val ≠ a.val := fun e => W.cut.other_ne a (Subtype.ext e)
  have iff' (d) : W.cut.cls d = W.cut.cls a.val ∧ W.join d = d ↔
      d = a.val ∨ d = b.val := by
    constructor
    · rintro ⟨hd,j⟩
      exact ((W.cut.leaf_class a ⟨d,j⟩).mp hd.symm).imp
        (congrArg Subtype.val) (congrArg Subtype.val)
    rintro (rfl|rfl)
    · exact ⟨rfl,a.property⟩
    exact ⟨W.cut.cls_other _,b.property⟩
  let f (x : I × Bool) := if W.kind x.1 = k then 1 else 0
  have sum (x) : (∑ d, if d = x then f d else 0) = f x := by simp
  change fibre _ _ _ = f a.val + f b.val
  rw [← sum a.val,← sum b.val,← sum_add_distrib,fibre,sum_filter]
  apply sum_congr rfl
  intro d _
  try dsimp only
  simp only [← ite_and,← and_assoc,iff']
  by_cases h : d = a.val
  · simp [f,h,ne.symm]
  by_cases t : d = b.val <;> simp [h,t,ne,f]

theorem visit_count (c : W.cut.Class) : (W.record c).Closed ∨
    (W.record c).visits false + (W.record c).visits true = 2 := by
  by_cases e : (W.record c).Closed
  · exact .inl e
  rw [W.is_closed] at e
  push_neg at e
  obtain ⟨d,rfl,j⟩ := e
  right
  let a : Leaf W.join := ⟨d,j⟩
  change (W.record (W.cut.cls a.val)).visits false + (W.record (W.cut.cls a.val)).visits true = _
  rw [W.visits_pair,W.visits_pair]
  cases W.kind a.val.1 <;> cases W.kind (W.cut.other a).val.1 <;> decide

theorem total_marks [Fintype W.cut.Class] :
    ∑ c, (W.record c).marks = ∑ i, if W.mark i then 1 else 0 := sum_fibre _ _

def tally (f : WalkData → ℕ) := ∑ c, f (W.record c)

structure Pays : Prop where
  bound : W.tally WalkData.charge ≤ 2 * W.tally WalkData.marks
  extra : (∀ c, (W.record c).Closed → (W.record c).odd = 0) →
    (∃ c, (W.record c).Closed) →
    W.tally WalkData.charge + 4 ≤ 2 * W.tally WalkData.marks
  tight : (∀ c, (W.record c).odd = 0) →
    W.tally WalkData.charge = 2 * W.tally WalkData.marks →
    4 ∣ W.tally (fun d => d.visits false)

/-- No odd return on this shore. Closed circuits are not counted here. -/
def Clean (k : Bool) : Prop := ∀ c, 0 < (W.record c).visits k → (W.record c).odd = 0

def EvenCycles : Prop := ∀ c, (W.record c).Closed → (W.record c).odd = 0

def NoCrossing := ∀ c, (W.record c).crosses = 0
def Meets (k : Bool) := ∃ c, 0 < (W.record c).visits k
def Both := W.Meets false ∧ W.Meets true
def Loop := ∃ c, (W.record c).Closed

theorem meets_port (k : Bool) :
    W.Meets k ↔ ∃ d, W.join d = d ∧ W.kind d.1 = k := by
  simp only [Meets,visit_iff]
  constructor
  · rintro ⟨_,d,_,h⟩
    exact ⟨d,h⟩
  rintro ⟨d,h⟩
  exact ⟨_,d,rfl,h⟩

end Wiring

end
end PolygonDissection.Research.RowGraph
end

section
-- Source: PolygonDissection/LeafComponentRestriction.lean
-- Modified for Lean 4.32.2 by the RegularJordan port; upstream 757b4a18, Apache-2.0.
-- import hoisted: import PolygonDissection.LeafComponentBalance

/-! Restriction of incidence sums to one actual VD component.
The ambient edge labels and angle weights are unchanged. In particular
parallel corner occurrences are not contracted or merged. -/
namespace PolygonDissection.LeafComponentRestriction
open scoped BigOperators
open LeafVDComponent LeafComponentBalance
noncomputable section

variable {V E : Type*} [Fintype V] [Fintype E]
variable (u v : E → V) (r : V)
variable [Fintype (CV u v r)] [Fintype (CE u v r)]

theorem no_incidence_outside (x : CV u v r) (e : E)
    (he : ¬ Connected u v r (u e)) :
    u e ≠ x.val ∧ v e ≠ x.val := by
  constructor
  · intro h
    exact he (h.symm ▸ x.property)
  · intro h
    exact he ((edge_connected_iff u v r e).mpr (h.symm ▸ x.property))

/-- The generic finite sum restriction is used for angle weights,
degrees, and any other vertex-local contribution. -/
theorem sum_restrict {M : Type*} [AddCommMonoid M] (g : E → M)
    (hz : ∀ e, ¬ Connected u v r (u e) → g e = 0) :
    (∑ e : CE u v r, g e.val) = ∑ e : E, g e := by
  classical
  let S := (Finset.univ : Finset E).filter
    (fun e => Connected u v r (u e))
  have hS : ∀ e : E, e ∈ S ↔ Connected u v r (u e) := by
    intro e
    simp [S]
  have heq : (∑ e : CE u v r, g e.val) = ∑ e ∈ S, g e := by
    symm
    apply Finset.sum_bij (fun e he => (⟨e,(hS e).mp he⟩ : CE u v r))
    · intro e he
      exact Finset.mem_univ _
    · intro a ha b hb hab
      exact congrArg Subtype.val hab
    · intro e _
      exact ⟨e.val,(hS e.val).mpr e.property,Subtype.ext rfl⟩
    · intro e he
      rfl
  rw [heq]
  apply Finset.sum_subset (Finset.subset_univ S)
  intro e _ he
  exact hz e (fun h => he ((hS e).mpr h))

theorem demand_restrict (w : E → ℝ) (x : CV u v r) :
    demand (src u v r) (dst u v r) (fun e => w e.val) x =
      demand u v w x.val := by
  classical
  unfold demand
  calc
    _ = ∑ e : CE u v r, ((if u e.val = x.val then w e.val else 0) -
        (if v e.val = x.val then w e.val else 0)) := by
      apply Finset.sum_congr rfl
      intro e _
      simp [src,dst,Subtype.ext_iff]
    _ = _ := sum_restrict u v r
      (fun e => (if u e = x.val then w e else 0) - (if v e = x.val then w e else 0))
      (fun e he => by
        obtain ⟨hu,hv⟩ := no_incidence_outside u v r x e he
        simp [hu,hv])

theorem degree_restrict (x : CV u v r) :
    LeafTreeSupport.degree (src u v r) (dst u v r) x =
      LeafTreeSupport.degree u v x.val := by
  classical
  unfold LeafTreeSupport.degree
  calc
    _ = ∑ e : CE u v r, ((if u e.val = x.val then (1:ℕ) else 0) +
        (if v e.val = x.val then 1 else 0)) := by
      apply Finset.sum_congr rfl
      intro e _
      simp [src,dst,Subtype.ext_iff]
    _ = _ := sum_restrict u v r
      (fun e => (if u e = x.val then (1 : ℕ) else 0) + (if v e = x.val then 1 else 0))
      (fun e he => by
        obtain ⟨hu,hv⟩ := no_incidence_outside u v r x e he
        simp [hu,hv])

/-- One global local-demand equation gives the integer balance and
the rank equation in the actual component, with the same rank as
used in the return obstruction. -/
theorem component_supply (w : E → ℝ) (b : V → ℤ)
    (hb : ∀ x, demand u v w x = (b x : ℝ)) :
    (∑ x : CV u v r, b x.val) = 0 ∧
    2*(rank u v r : ℤ) =
      2+∑ x : CV u v r, ((LeafTreeSupport.degree u v x.val : ℤ)-2) := by
  classical
  have hbal := demand_sum (src u v r) (dst u v r) (fun e => w e.val)
  simp_rw [demand_restrict,hb] at hbal
  have hsum : (∑ x : CV u v r, b x.val) = 0 := by exact_mod_cast hbal
  refine ⟨hsum,?_⟩
  have hc := ReducedIncidence.connected_edge_lower_bound (K := ℚ)
    (base u v r) (src u v r) (dst u v r) (connected u v r)
  have he := degree_excess_sum (src u v r) (dst u v r)
  simp_rw [degree_restrict] at he
  unfold rank
  rw [Nat.card_eq_fintype_card,Nat.card_eq_fintype_card,he]
  omega

/-- Pass to important vertices by deleting zero contributions,
not by contracting the actual graph or changing its cycle rank. -/
theorem compact_component_supply {B : Type*} [Fintype B]
    (ι : B → CV u v r) (hι : Function.Injective ι)
    (w : E → ℝ) (b : V → ℤ)
    (hb : ∀ x, demand u v w x = (b x : ℝ))
    (hz : ∀ x : CV u v r, (¬ ∃ i, ι i = x) →
      b x.val = 0 ∧ LeafTreeSupport.degree u v x.val = 2) :
    (∑ i, b (ι i).val) = 0 ∧
    2*(rank u v r : ℤ) =
      2+∑ i, ((LeafTreeSupport.degree u v (ι i).val : ℤ)-2) := by
  have h := component_supply u v r w b hb
  constructor
  · rw [sum_on_important ι hι (fun x => b x.val)
      (fun x hx => (hz x hx).1)]
    exact h.1
  · rw [sum_on_important ι hι (fun x => (LeafTreeSupport.degree u v x.val : ℤ)-2)
      (fun x hx => by (try dsimp only); rw [(hz x hx).2]; decide)]
    exact h.2

end
end PolygonDissection.LeafComponentRestriction
end
