-- MODIFIED source layout / imports for Lean 4.32.2 by the RegularJordan port.
-- Based on Kaito Ariga, kanicoro0/regular-polygon-dissection, 757b4a18eea87584707afe09edc34cd3d36325cd.
-- Apache-2.0. See the vendor license and attribution.
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Abel
import Mathlib.Topology.LocallyConstant.Basic
import PortedPolygonal.Chunk000
import PortedPolygonal.Chunk001
import PortedPolygonal.Chunk003

section
-- Source: PolygonDissection/RayParityPlane.lean
-- Modified for Lean 4.32.2 by the RegularJordan port; upstream 757b4a18, Apache-2.0.
-- import hoisted: import PolygonDissection.RayParityGeometry

open Set
namespace PolygonDissection.RayParityPlane
open AffineSectorTransport GeometricSubdivision LocalPolygonGeometry RayParityGeometry

def shearX (c : ℝ) (p : Plane) : ℝ := p.1 + c*p.2

theorem continuous_shearX (c : ℝ) : Continuous (shearX c) := by
  unfold shearX
  fun_prop

/-- Avoid only the finitely many forbidden slopes of actual edges,
not the horizontal coincidences of every pair of vertices. -/
theorem exists_nonvertical {E : Type*} [Fintype E]
    (a b : E → Plane) (hne : ∀ e, a e ≠ b e) :
    ∃ c : ℝ, ∀ e, shearX c (a e) ≠ shearX c (b e) := by
  classical
  let forbidden := (Finset.univ : Finset E).image
    (fun e => ((a e).1-(b e).1)/((b e).2-(a e).2))
  obtain ⟨c,hc⟩ := forbidden.exists_notMem
  refine ⟨c,?_⟩
  intro e he
  by_cases h : (b e).2 = (a e).2
  · apply hne e
    apply Prod.ext
    · unfold shearX at he
      rw [h] at he
      linarith
    · exact h.symm
  · apply hc
    apply Finset.mem_image.mpr
    refine ⟨e,Finset.mem_univ _,?_⟩
    apply (div_eq_iff (sub_ne_zero.mpr h)).mpr
    unfold shearX at he
    linarith

theorem shear_edgePoint (c : ℝ) (a b : Plane) (t : ℝ) :
    shearX c (edgePoint a b t) =
      shearX c a + t*(shearX c b-shearX c a) := by
  unfold shearX edgePoint
  dsimp
  ring

/-- Interpolation in sheared coordinates is exactly membership in the
original closed straight cell. This does not move the actual polygon. -/
theorem mem_edge_iff (c : ℝ) (a b p : Plane)
    (hab : shearX c a < shearX c b) :
    p ∈ edgeSet a b ↔
      shearX c a ≤ shearX c p ∧ shearX c p ≤ shearX c b ∧
      p.2 = height (shearX c a) (shearX c b) a.2 b.2 (shearX c p) := by
  have hd : 0 < shearX c b-shearX c a := sub_pos.mpr hab
  have hn := ne_of_gt hd
  constructor
  · rintro ⟨t,ht,rfl⟩
    rw [shear_edgePoint]
    refine ⟨?_,?_,?_⟩
    · nlinarith [mul_nonneg ht.1 (le_of_lt hd)]
    · nlinarith [mul_nonneg (sub_nonneg.mpr ht.2) (le_of_lt hd)]
    · change a.2+t*(b.2-a.2) =
        height (shearX c a) (shearX c b) a.2 b.2
          (shearX c a + t*(shearX c b-shearX c a))
      unfold height
      field_simp [hn] <;> ring
  · rintro ⟨ha,hb,hy⟩
    let t := (shearX c p-shearX c a)/(shearX c b-shearX c a)
    have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.mpr ha) (le_of_lt hd)
    have ht1 : t ≤ 1 := by
      dsimp [t]
      apply (div_le_iff₀ hd).mpr
      linarith
    refine ⟨t,⟨ht0,ht1⟩,?_⟩
    have hX : shearX c (edgePoint a b t) = shearX c p := by
      rw [shear_edgePoint]
      dsimp [t]
      field_simp [hn] <;> ring
    have hY : (edgePoint a b t).2 = p.2 := by
      change a.2+t*(b.2-a.2) = p.2
      rw [hy]
      unfold height t
      ring
    apply Prod.ext
    · unfold shearX at hX
      rw [hY] at hX
      linarith
    · exact hY

/-- The geometric off-edge premise is now just nonmembership in the
original closed cell. -/
theorem off_edge (c : ℝ) (a b p : Plane)
    (hab : shearX c a < shearX c b) (hp : p ∉ edgeSet a b)
    (ha : shearX c a ≤ shearX c p) (hb : shearX c p ≤ shearX c b) :
    p.2 ≠ height (shearX c a) (shearX c b) a.2 b.2 (shearX c p) :=
  fun hy => hp ((mem_edge_iff c a b p hab).mpr ⟨ha,hb,hy⟩)

/-- A vertical displacement in the chosen horizontal coordinate is an
ordinary continuous straight path in the original plane. -/
def transverse (c : ℝ) (p : Plane) (t : ℝ) : Plane :=
  (p.1-c*t,p.2+t)

theorem transverse_zero (c : ℝ) (p : Plane) : transverse c p 0 = p := by
  simp [transverse]

theorem continuous_transverse (c : ℝ) (p : Plane) :
    Continuous (transverse c p) := by
  unfold transverse
  fun_prop

theorem transverse_shearX (c : ℝ) (p : Plane) (t : ℝ) :
    shearX c (transverse c p t) = shearX c p := by
  unfold shearX transverse
  dsimp
  ring

section FiniteCells
open RayParityAlgebra
variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]

noncomputable def planeValue (c : ℝ) (P : V → Plane)
    (u v : E → V) (w : E → ZMod 2) : Plane → ZMod 2 :=
  value (shearX c) Prod.snd (fun a => shearX c (P a)) (fun a => (P a).2) u v w

/-- The local-constancy premise now uses the original closed cells only. -/
theorem plane_value_locally_constant (c : ℝ) (P : V → Plane)
    (u v : E → V) (w : E → ZMod 2)
    (horder : ∀ e, shearX c (P (u e)) < shearX c (P (v e)))
    (heven : ∀ a, incidence u v w a = 0) (p : Plane)
    (hoff : ∀ e, p ∉ edgeSet (P (u e)) (P (v e))) :
    ∃ U : Set Plane, IsOpen U ∧ p ∈ U ∧
      ∀ z ∈ U, planeValue c P u v w z = planeValue c P u v w p :=
  value_locally_constant (shearX c) Prod.snd (continuous_shearX c) continuous_snd
    (fun a => shearX c (P a)) (fun a => (P a).2) u v w horder heven p
    (fun e => off_edge c (P (u e)) (P (v e)) p (horder e) (hoff e))

/-- At the actual cell midpoint, arbitrarily small transverse samples
have the required parity difference. The caller's neighborhood can
include both owners' interior germs and their boundary trace values. -/
theorem midpoint_cross (c : ℝ) (P : V → Plane)
    (u v : E → V) (w : E → ZMod 2)
    (horder : ∀ e, shearX c (P (u e)) < shearX c (P (v e))) (e : E)
    (p : Plane) (hp : p = edgePoint (P (u e)) (P (v e)) (1/2))
    (hoff : ∀ f, f ≠ e → p ∉ edgeSet (P (u f)) (P (v f)))
    (N : Set Plane) (hN : IsOpen N) (hpN : p ∈ N) :
    ∃ t : ℝ, 0 < t ∧ transverse c p (-t) ∈ N ∧ transverse c p t ∈ N ∧
      planeValue c P u v w (transverse c p (-t)) -
        planeValue c P u v w (transverse c p t) = w e := by
  have ha : shearX c (P (u e)) < shearX c p := by
    rw [hp,shear_edgePoint]
    linarith [horder e]
  have hb : shearX c p < shearX c (P (v e)) := by
    rw [hp,shear_edgePoint]
    linarith [horder e]
  have hmem : p ∈ edgeSet (P (u e)) (P (v e)) := by
    exact ⟨1/2,⟨by norm_num,by norm_num⟩,hp.symm⟩
  have hheight := ((mem_edge_iff c (P (u e)) (P (v e)) p (horder e)).mp hmem).2.2
  obtain ⟨U,hU,hpU,hcross⟩ := value_cross (shearX c) Prod.snd
    (continuous_shearX c) continuous_snd
    (fun a => shearX c (P a)) (fun a => (P a).2) u v w horder p e ha hb hheight
    (fun f hf => off_edge c (P (u f)) (P (v f)) p (horder f) (hoff f hf))
  let W := transverse c p ⁻¹' (N ∩ U)
  have hW : IsOpen W := (hN.inter hU).preimage (continuous_transverse c p)
  have h0 : (0 : ℝ) ∈ W := by
    change transverse c p 0 ∈ N ∩ U
    rw [transverse_zero]
    exact ⟨hpN,hpU⟩
  obtain ⟨r,hr,hrW⟩ := Metric.isOpen_iff.mp hW 0 h0
  let t := r/2
  have ht : 0 < t := by dsimp [t]; linarith
  have hplus : t ∈ W := hrW (by
    rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_pos ht]
    dsimp [t]
    linarith)
  have hminus : -t ∈ W := hrW (by
    rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_neg (neg_neg_of_pos ht),neg_neg]
    dsimp [t]
    linarith)
  change transverse c p t ∈ N ∩ U at hplus
  change transverse c p (-t) ∈ N ∩ U at hminus
  refine ⟨t,ht,hminus.1,hplus.1,?_⟩
  exact hcross _ hminus.2 _ hplus.2
    (transverse_shearX c p (-t)) (transverse_shearX c p t)
    (by change p.2 + -t < p.2; linarith)
    (by change p.2 < p.2+t; linarith)

end FiniteCells

end PolygonDissection.RayParityPlane

end

section
-- Source: PolygonDissection/Research/RowGraph/RightBlocks.lean
-- import hoisted: import PolygonDissection.Research.RowGraph.TotalEstimate

/-! # Two singleton rows and a closed odd circuit on an even rim -/
namespace PolygonDissection.Research.RowGraph
open Equiv Equiv.Perm LeafPairTransport Finset
open scoped Classical BigOperators
noncomputable section

namespace Wiring
variable {I : Type*} [Fintype I] (W : Wiring I)

/-- An odd side total with at most two marks leaves exactly one
mark. This argument counts the remaining rows all at once. -/
theorem single_odd {X : Type*} {s : Finset X} (f g : X → ℕ)
    (le : ∑ i ∈ s, f i ≤ 2) (odd : (∑ i ∈ s, g i) % 2 = 1)
    (same : ∀ i ∈ s, f i % 2 = g i % 2) :
    ∃ j ∈ s, f j = 1 ∧ ∀ i ∈ s, i ≠ j → f i = 0 := by
  have a : (∑ i ∈ s, f i) % 2 = 1 := by
    rw [← odd,Finset.sum_nat_mod,Finset.sum_nat_mod s 2 g]
    exact congrArg (· % 2) (sum_congr rfl same)
  obtain ⟨j,m,h⟩ : ∃ j ∈ s, 0 < f j := by
    by_contra n
    push_neg at n
    have t := sum_eq_zero (s := s) (f := f) (fun i hi => Nat.eq_zero_of_le_zero (n i hi))
    omega
  have e := sum_erase_add s f m
  exact ⟨j,m,by omega,fun i p n => (sum_eq_zero_iff.mp
    (show ∑ z ∈ s.erase j, f z = 0 by omega) i (mem_erase.mpr ⟨n,p⟩))⟩

variable (h : ∀ b, (W.part b).Bounds) (paid : W.total = W.tally WalkData.marks)
    (y : W.oddEnds true = 0) (u : W.crossings + W.taxes = 1)
    (v : W.reserve ≤ 2) (ev : 2 ∣ W.sides true)

theorem paid_right (b) (n : ¬(W.part b).Meets false)
    (t : (W.part b).bill = (W.part b).tally WalkData.marks) (y : (W.part b).oddEnds true = 0) :
    (W.part b).circuits = (W.part b).tally WalkData.marks := by
  have a := (W.part b).pure_count (fun m => n m.1)
  rw [bill,a.1,a.2,(W.part b).no_ends n,y] at t
  omega

include h paid y u v ev in
theorem right_blocks (f : W.Block) (mix : (W.part f).Both) :
    (W.part f).sides true = 1 ∧
    (∀ b, (W.part b).Meets false ∨ (W.part b).Meets true) ∧
    0 < W.oddCycles ∧
    ∃ g ≠ f, ¬ (W.part g).Meets false ∧ (W.part g).sides true = 1 ∧
      ∀ b, b ≠ f → b ≠ g → (W.part b).Meets true → (W.part b).tally WalkData.marks = 0 := by
  have zero (b) : (W.part b).oddEnds true = 0 :=
    sum_eq_zero_iff.mp ((W.sum_odd_ends true).trans y) _ (mem_univ b)
  let k (b) := (W.part b).crossings + (W.part b).toll
  have t : 1 ≤ k f := (W.part f).toll_pos mix
  have s := sum_erase_add _ k (mem_univ f)
  rw [show ∑ i, k i = 1 from (W.sum_mix h).trans u] at s
  have single := (h f).one_side mix (W.paid h paid f) (zero f) (show k f = 1 by omega)
  let A := univ.erase f
  let L (b) := (W.part b).sides true
  let q (b) := if (W.part b).Meets false then 0 else (W.part b).circuits
  have le : ∑ b ∈ A, q b ≤ 2 :=
    (sum_le_sum_of_subset_of_nonneg (subset_univ A) (fun _ _ _ => Nat.zero_le _)).trans
      ((sum_le_sum (s := univ) (f := q) (g := fun b => (W.part b).circuits)
        (fun _ _ => by dsimp only [q];split <;> omega)).trans v)
  have odd : (∑ b ∈ A, L b) % 2 = 1 := by
    have sub := sum_erase_add _ L (mem_univ f)
    rw [show L f = 1 from single,show ∑ b, L b = W.sides true from W.sum_sides h true] at sub
    unfold A;omega
  have right (b) (n : ¬(W.part b).Meets false) : q b = (W.part b).tally WalkData.marks :=
    (if_neg n).trans (W.paid_right b n (W.paid h paid b) (zero b))
  have pure (b) (m : b ∈ A) (p : (W.part b).Meets true) : ¬ (W.part b).Meets false := by
    intro l
    have a : 1 ≤ k b := (W.part b).toll_pos ⟨l,p⟩
    have b := single_le_sum (f := k) (s := A) (fun _ _ => Nat.zero_le _) m
    unfold A at b
    omega
  have parity (b) (m : b ∈ A) : q b % 2 = L b % 2 := by
    by_cases p : (W.part b).Meets false
    · have z : L b = 0 := Nat.eq_zero_of_not_pos (fun t => pure b m ((h b).rim _ |>.mpr t) p)
      simp [q,p,z]
    have z : (W.part b).sides false = 0 := Nat.eq_zero_of_not_pos (mt ((h b).rim _).mpr p)
    rw [right b p,(h b).parity,z,zero_add]
  obtain ⟨g,m,unit,nil⟩ := single_odd q L le odd parity
  have one (b) (e : b ∈ A) : q b ≤ 1 := by
    by_cases n : b = g
    · rw [n,unit]
    rw [nil b e n];omega
  have outer (b) : (W.part b).Meets false ∨ (W.part b).Meets true := by
    by_cases b' : b = f
    · exact .inl (b'.symm ▸ mix.1)
    by_contra nn
    push_neg at nn
    have low := (h b).inside nn.1 nn.2
    rw [← right _ nn.1] at low
    have := one b (mem_erase.mpr ⟨b',mem_univ b⟩)
    omega
  have n : ¬ (W.part g).Meets false := fun p => by simp [q,p] at unit
  obtain ⟨l,o⟩ := (h g).singleton n ((outer g).resolve_left n) ((right _ n).symm.trans unit) (zero g)
  have e : 0 < W.oddCycles := by
    rw [← W.sum_odd_cycles]
    exact o.trans_le (single_le_sum (f := fun j => (W.part j).oddCycles)
      (fun _ _ => Nat.zero_le _) (mem_univ _))
  refine ⟨single,outer,e,g,(mem_erase.mp m).1,n,l,?_⟩
  intro b bf bg hb
  have mem : b ∈ A := mem_erase.mpr ⟨bf,mem_univ b⟩
  exact (right b (pure _ mem hb)).symm.trans (nil _ mem bg)

end Wiring

end
end PolygonDissection.Research.RowGraph
end

section
-- Source: PolygonDissection/Research/RowGraph/RimParity.lean
-- import hoisted: import PolygonDissection.Research.RowGraph.TotalEstimate

/-! # Odd returns on one exterior

When the symmetric row bound has no slack and the closed
circuits have even mark counts, each rim with an odd number
of sides needs an odd return of its own.
-/
namespace PolygonDissection.Research.RowGraph
open Equiv Equiv.Perm LeafPairTransport
open scoped Classical BigOperators
noncomputable section

open Finset

namespace Wiring
variable {I : Type*} [Fintype I] (W : Wiring I)

theorem pays_part (b : W.Block) {α : ℝ} (o : W.Ordered α) (irr : Irrational α) : (W.part b).Pays :=
  (W.bounds_part o irr b).pays (W.ordered_part b o)

theorem tight_shore {α : ℝ} (o : W.Ordered α) (irr : Irrational α)
    {k : Bool} (zero : W.Clean k) (none : W.EvenCycles)
    (eq : W.tally WalkData.charge = 2 * W.tally WalkData.marks) :
    4 ∣ W.tally (fun r => r.visits k) := by
  rw [tally_parts,tally_parts,mul_sum] at eq
  have every := (sum_eq_sum_iff_of_le (fun b _ => (W.pays_part b o irr).bound)).mp eq
  rw [tally_parts]
  apply dvd_sum
  intro b hb
  exact (W.bounds_part o irr b).even_of_clean (W.ordered_part b o)
    (W.clean_part zero b) (W.even_part none b) (every b hb)

/-- Add all costs once. Every mixed component without crossings
costs two marks, independently of the extra cost for closed circuits. -/
theorem global_payment (h : ∀ b, (W.part b).Bounds) :
    W.tally WalkData.charge + 4 * W.taxes + (if W.EvenCycles ∧ W.Loop then 4 else 0) ≤
      2 * W.tally WalkData.marks := by
  have bound := W.total_le h
  have e : W.tally WalkData.charge = W.tally WalkData.crosses + 2 * W.tally WalkData.odd := by
    simp only [tally,WalkData.charge,sum_add_distrib,mul_sum]
  rw [e,W.twice_cross h,W.odd_split]
  unfold total at bound
  split
  · next z =>
    have := W.even_reserve z.1 z.2
    have := W.odd_cycles_zero.mpr z.1
    omega
  have := W.cycle_reserve
  omega

theorem pays {α : ℝ} (o : W.Ordered α) (irr : Irrational α) : W.Pays := by
  have g := W.global_payment (W.bounds_part o irr)
  refine ⟨by omega,?_,fun zero => W.tight_shore o irr (fun i _ => zero i) (fun i _ => zero i)⟩
  intro even loop
  rw [if_pos (show W.EvenCycles ∧ W.Loop from ⟨even,loop⟩)] at g
  omega

theorem simultaneous {α : ℝ} (o : W.Ordered α) (irr : Irrational α)
    (none : W.NoCrossing) (mix : ¬W.Separated) :
    W.tally WalkData.charge + 4 + (if W.EvenCycles ∧ W.Loop then 4 else 0) ≤
      2 * W.tally WalkData.marks := by
  have h := W.bounds_part o irr
  have := W.global_payment h
  have := W.total_mix h mix
  have := W.crossings_zero none
  omega

end Wiring

end
end PolygonDissection.Research.RowGraph
end

section
-- Source: PolygonDissection/Research/RowGraph/ShoreAccount.lean
-- import hoisted: import PolygonDissection.Research.RowGraph.TotalEstimate
-- import hoisted: import PolygonDissection.Research.RowGraph.SplitRows

/-! # Sum the one-sided cost over the blocks that meet the first rim -/
namespace PolygonDissection.Research.RowGraph
open Equiv Equiv.Perm LeafPairTransport Finset
open scoped Classical BigOperators
noncomputable section

namespace Wiring
variable {I : Type*} [Fintype I] (W : Wiring I)

def leftBlocks := univ.filter (fun b => (W.part b).Meets false)
def rightOnly := univ \ W.leftBlocks
def leftReserve := ∑ b ∈ W.leftBlocks, (W.part b).circuits
def rightExcess := ∑ b ∈ W.rightOnly, ((W.part b).tally WalkData.marks - (W.part b).sides true)

theorem in_left {b} : b ∈ W.leftBlocks ↔ (W.part b).Meets false := by simp [leftBlocks]
theorem in_right {b} : b ∈ W.rightOnly ↔ ¬(W.part b).Meets false := by
  simp [rightOnly,leftBlocks]

def paysLeft := W.sides true + W.oddEnds false + W.leftReserve + W.taxes + W.rightExcess

def TightRight : Prop := ∀ b ∈ W.rightOnly, (W.part b).sides true = (W.part b).tally WalkData.marks

def OneSided : Prop :=
  W.sides true + W.oddEnds false + W.circuits + W.toll = W.tally WalkData.marks

variable {α : ℝ} (o : W.Ordered α) (sp : W.AllSplit true)
    (h : ∀ b, (W.part b).Bounds)

include h

theorem even_excess : 2 ∣ W.rightExcess := by
  apply dvd_sum
  intro b m
  have z : (W.part b).sides false = 0 := Nat.eq_zero_of_not_pos
    (mt ((h b).rim false).mpr (W.in_right.mp m))
  have eq := (h b).parity
  omega

include o sp
omit h in
theorem exact_right (e : W.rightExcess = 0) : W.TightRight := by
  intro b m
  have z := sum_eq_zero_iff.mp e b m
  have := ((W.part b).split_cost (W.ordered_part b o) (sp.restrict b)).1
  omega

theorem left_account :
    W.paysLeft ≤ W.tally WalkData.marks ∧ (W.paysLeft = W.tally WalkData.marks →
      ∀ b ∈ W.leftBlocks, (W.part b).OneSided) := by
  let l (b) := (W.part b).sides true + (W.part b).oddEnds false + (W.part b).toll +
    (if b ∈ W.leftBlocks then (W.part b).circuits else 0) +
    (if b ∈ W.rightOnly then (W.part b).tally WalkData.marks - (W.part b).sides true else 0)
  have total : ∑ b, l b = W.paysLeft := by
    simp only [l,sum_add_distrib,← sum_filter,filter_mem_eq_inter,univ_inter,W.sum_sides h,
      W.sum_odd_ends,paysLeft,taxes,leftReserve,rightExcess]
    omega
  have left (b) (m : b ∈ W.leftBlocks) : l b =
      (W.part b).sides true + (W.part b).oddEnds false + (W.part b).circuits + (W.part b).toll := by
    have n : b ∉ W.rightOnly := fun t => (W.in_right.mp t) (W.in_left.mp m)
    simp only [l,if_pos m,if_neg n]
    omega
  have budget (b) (_ : b ∈ (univ : Finset W.Block)) : l b ≤ (W.part b).tally WalkData.marks := by
    by_cases m : b ∈ W.leftBlocks
    · rw [left _ m]
      by_cases r : (W.part b).Meets true
      · exact (h b).shore ⟨W.in_left.mp m,r⟩ false
      have z := Nat.eq_zero_of_not_pos (mt ((h b).rim true).mpr r)
      have a := (h b).bound
      unfold bill at a
      omega
    have n := mt W.in_left.mpr m
    have e := (W.part b).pure_count (fun t => n t.1)
    have side := ((W.part b).split_cost (W.ordered_part b o) (sp.restrict b)).1
    simp only [l,if_neg m,if_pos (W.in_right.mpr n),e.2,(W.part b).no_ends n]
    omega
  rw [← total,W.tally_parts]
  refine ⟨sum_le_sum budget,fun eq b m => ?_⟩
  exact (left b m).symm.trans ((sum_eq_sum_iff_of_le budget).mp eq b (mem_univ b))

omit o sp h

theorem loop_cost (loop : W.Loop) : 0 < W.circuits := by
  by_cases z : W.oddCycles = 0
  · rw [circuits,if_pos ⟨W.odd_cycles_zero.mp z,loop⟩]
    omega
  unfold circuits
  omega

theorem cost_left {B : W.Block} (m : B ∈ W.leftBlocks) :
    (W.part B).circuits ≤ W.leftReserve :=
  single_le_sum (f := fun b => (W.part b).circuits) (fun _ _ => Nat.zero_le _) m

theorem loop_district {c} (cl : (W.record c).Closed)
    (m : W.district c ∈ W.leftBlocks) : 0 < W.leftReserve := by
  obtain ⟨⟨B,x⟩,rfl⟩ := W.partition.surjective c
  change (W.record (W.pieceClass B x)).Closed at cl
  change W.district (W.pieceClass B x) ∈ W.leftBlocks at m
  rw [W.record_piece] at cl
  rw [W.district_piece] at m
  exact ((W.part B).loop_cost ⟨x,cl⟩).trans_le (W.cost_left m)

def rightOdd := ∑ b ∈ W.rightOnly, (W.part b).oddCycles

theorem odd_reserve (small : W.leftReserve ≤ 1) :
    W.leftReserve + W.rightOdd = W.oddCycles := by
  have e (B) (m : B ∈ W.leftBlocks) : (W.part B).circuits = (W.part B).oddCycles := by
    have z := (W.cost_left m).trans small
    unfold circuits at *
    split at z
    · omega
    rw [if_neg ‹_›,add_zero]
  unfold leftReserve rightOdd rightOnly
  rw [sum_congr rfl e,add_comm,sum_sdiff (subset_univ W.leftBlocks),W.sum_odd_cycles]

theorem odd_bound : W.rightOdd ≤ ∑ b ∈ W.rightOnly, (W.part b).tally WalkData.marks := by
  apply sum_le_sum
  intro b _
  apply le_trans _ (W.part b).odd_le
  rw [odd_split]
  exact Nat.le_add_left _ _

include h in
theorem right_meets (exact' : W.TightRight) {B} (m : B ∈ W.rightOnly) :
    (W.part B).Meets true := by
  by_contra n
  have z := (h B).inside (W.in_right.mp m) n
  have p := exact' B m
  exact n (((h B).rim _).mpr (by omega))

include o sp

theorem right_end (tight : W.TightRight) {i} (m : W.block i ∈ W.rightOnly) :
    W.kind i = true ∧ (W.join (i,true) = (i,true) ↔ ¬W.join (i,false) = (i,false)) ∧
    (∀ t, W.join (i,t) ≠ (i,t) → W.mark (W.node (i,t))) := by
  let B := W.block i
  let j : W.Within B := ⟨i,rfl⟩
  obtain ⟨s,a,b⟩ := (W.part B).split_ends (W.ordered_part B o) (sp.restrict B)
    (W.in_right.mp m) (tight B m) j
  have e (t) : (W.part B).join (j,t) = (j,t) ↔ W.join (i,t) = (i,t) := by
    rw [← (W.include_inj B).eq_iff,W.include_link]
    rfl
  rw [e,e] at a
  refine ⟨s,a,fun t ne => ?_⟩
  have y := ((W.embedding B).mark _).mpr (b t (mt (e t).mp ne))
  cases t <;> exact y

end Wiring

end
end PolygonDissection.Research.RowGraph
end

section
-- Source: PolygonDissection/CellIncidence.lean
-- import hoisted: import PolygonDissection.DirectedCells
-- import hoisted: import PolygonDissection.LocalRotationCover

open Set
namespace PolygonDissection.CellIncidence
open AffineSectorTransport GeometricSubdivision LocalPolygonGeometry
open CellOwnerWitness CellFaceOrder DirectedCells LocalRotationCover CommonEdgeOwners
noncomputable section

variable {I : Type*} {n : I → ℕ} {v : ∀ i, Fin (n i) → Plane}
  {s : ∀ i, Fin (n i) → Finset ℝ} {Q : I → Set Plane}

theorem overlap_boundary (hc : ∀ i, IsClosed (Q i))
    (hreg : ∀ i, closure (interior (Q i)) = Q i)
    (hdis : Pairwise (fun i j => Disjoint (interior (Q i)) (interior (Q j))))
    {i j : I} (hne : i ≠ j) {p : Plane} (hi : p ∈ Q i) (hj : p ∈ Q j) :
    p ∈ frontier (Q i) := by
  have hd := (hdis (Ne.symm hne)).closure_left isOpen_interior
  rw [hreg j] at hd
  rw [(hc i).frontier_eq]
  exact ⟨hi,fun h => Set.disjoint_left.mp hd hj h⟩

theorem cell_boundary (V : Finset Plane)
    (hb : ∀ i, frontier (Q i) = ⋃ k, ProblemStatement.edge (v i) k)
    (hex : ∀ i k t, t ∈ s i k ↔ 0 ≤ t ∧ t ≤ 1 ∧
      edgePoint (v i k) (v i (ProblemStatement.next k)) t ∈ V)
    (d : Occurrence n s) : occurrenceSet v s d ⊆ frontier (Q d.1) := by
  intro p hp
  rw [hb d.1]
  apply mem_iUnion.mpr
  refine ⟨d.2.1,?_⟩
  rw [ProblemStatement.edge,← SimplePolygonLocal.edgeSet_eq_segment]
  exact cell_subset_edge V _ _ _ (hex d.1 d.2.1) d.2.2 hp

theorem cell_endpoints (D : Data n v s Q) (V : Finset Plane)
    (hex : ∀ i k t, t ∈ s i k ↔ 0 ≤ t ∧ t ≤ 1 ∧
      edgePoint (v i k) (v i (ProblemStatement.next k)) t ∈ V)
    (d : Occurrence n s) :
    occurrenceSet v s d ∩ (V : Set Plane) = {D.start d,D.finish d} := by
  change cellSet (v d.1 d.2.1) (v d.1 (ProblemStatement.next d.2.1)) d.2.2 ∩
    (V : Set Plane) = _
  rw [cell_vertices V _ _ _ (hex d.1 d.2.1) d.2.2]
  exact (directed_endpoint_set (v d.1) (D.forward d.1) d.2).symm

/-- The whole cell contains each directed endpoint. -/
theorem endpoint_membership (D : Data n v s Q) (V : Finset Plane)
    (hex : ∀ i k t, t ∈ s i k ↔ 0 ≤ t ∧ t ≤ 1 ∧
      edgePoint (v i k) (v i (ProblemStatement.next k)) t ∈ V)
    (d : Occurrence n s) :
    D.start d ∈ occurrenceSet v s d ∩ (V : Set Plane) ∧
      D.finish d ∈ occurrenceSet v s d ∩ (V : Set Plane) := by
  rw [cell_endpoints D V hex d]
  simp

/-- A cell incident at a vertex can be chosen outgoing without changing
its geometric support: use its twin when necessary. -/
theorem outgoing_cell (D : Data n v s Q) (V : Finset Plane)
    (hex : ∀ i k t, t ∈ s i k ↔ 0 ≤ t ∧ t ≤ 1 ∧
      edgePoint (v i k) (v i (ProblemStatement.next k)) t ∈ V)
    (d : Occurrence n s) (p : Plane) (hp : p ∈ V)
    (hd : p ∈ occurrenceSet v s d) :
    ∃ e : Occurrence n s, D.start e = p ∧
      (e = d ∨ e = D.twin d) ∧ occurrenceSet v s e = occurrenceSet v s d := by
  have h : p ∈ occurrenceSet v s d ∩ (V : Set Plane) := ⟨hd,hp⟩
  rw [cell_endpoints D V hex d] at h
  rcases mem_insert_iff.mp h with hs | he
  · exact ⟨d,hs.symm,Or.inl rfl,rfl⟩
  · exact ⟨D.twin d,(D.twin_reverse d).1.trans (mem_singleton_iff.mp he).symm,
      Or.inr rfl,D.twin_cell d⟩

/-- At a listed vertex every incident face supplies its unique outgoing
occurrence, including a face in whose raw edge the vertex was inserted. -/
theorem incident_owner (D : Data n v s Q) (V : Finset Plane)
    (hb : ∀ i, frontier (Q i) = ⋃ k, ProblemStatement.edge (v i) k)
    (hex : ∀ i k t, t ∈ s i k ↔ 0 ≤ t ∧ t ≤ 1 ∧
      edgePoint (v i k) (v i (ProblemStatement.next k)) t ∈ V)
    (hvmem : ∀ i k, v i k ∈ V)
    (i : I) (p : Plane) (hp : p ∈ V) (hi : p ∈ frontier (Q i)) :
    ∃ d : Occurrence n s, d.1 = i ∧ D.start d = p := by
  obtain ⟨d,hd,hc⟩ := boundary_cell_cover Q n v s V hb hex hvmem i p hi
  have he : p ∈ occurrenceSet v s d ∩ (V : Set Plane) := ⟨hc,hp⟩
  rw [cell_endpoints D V hex d] at he
  rcases mem_insert_iff.mp he with h | h
  · exact ⟨d,hd,h.symm⟩
  · exact ⟨D.phi d,hd,(D.phi_endpoint d).trans (mem_singleton_iff.mp h).symm⟩

/-- The only geometric requirement not already present in the directed
cell witness is at-most-two ownership away from the common vertices.
It is supplied by the original raw-boundary theorem on the SAME witness. -/
theorem rotation_reaches [Fintype I] (D : Data n v s Q) (V : Finset Plane)
    (hb : ∀ i, frontier (Q i) = ⋃ k, ProblemStatement.edge (v i) k)
    (hex : ∀ i k t, t ∈ s i k ↔ 0 ≤ t ∧ t ≤ 1 ∧
      edgePoint (v i k) (v i (ProblemStatement.next k)) t ∈ V)
    (hvmem : ∀ i k, v i k ∈ V)
    (hc : ∀ i, IsClosed (Q i))
    (hreg : ∀ i, closure (interior (Q i)) = Q i)
    (hdis : Pairwise (fun i j => Disjoint (interior (Q i)) (interior (Q j))))
    (hcover : (⋃ i, Q i) = univ)
    (htwo : ∀ x ∉ V, ∀ i j k, i ≠ j → x ∈ Q i → x ∈ Q j → x ∈ Q k →
      k = i ∨ k = j)
    (a b : Occurrence n s) (hab : D.start a = D.start b) :
    ∃ m : ℕ, ((D.rho : Occurrence n s → Occurrence n s)^[m]) a = b := by
  classical
  let p := D.start a
  have hpV : p ∈ V := (endpoint_membership D V hex a).1.2
  have hpB : p ∈ frontier (Q a.1) :=
    cell_boundary V hb hex a (endpoint_membership D V hex a).1.1
  have hnotint (i : I) : p ∉ interior (Q i) := by
    by_cases hi : i = a.1
    · rw [hi]
      have h := hpB
      rw [(hc a.1).frontier_eq] at h
      exact h.2
    · have ha := hpB
      rw [(hc a.1).frontier_eq] at ha
      have hd := (hdis (Ne.symm hi)).closure_left isOpen_interior
      rw [hreg a.1] at hd
      exact fun h => Set.disjoint_left.mp hd ha.1 h
  haveI : Finite (Occurrence n s) := by
    dsimp [Occurrence]
    infer_instance
  let H := {d : Occurrence n s // D.start d = p}
  let r : H → H := fun d => ⟨D.rho d.val,(D.rho_start d.val).trans d.property⟩
  let own : H → I := fun d => d.val.1
  have hinj : Function.Injective r := by
    intro d e h
    exact Subtype.ext (D.rho.injective (congrArg Subtype.val h))
  have hown : Function.Injective own := by
    rintro ⟨⟨i,d⟩,hd⟩ ⟨⟨j,e⟩,he⟩ h
    change i = j at h
    subst j
    have hh : d = e := D.start_injective i (hd.trans he.symm)
    subst e
    rfl
  obtain ⟨U,hU,hpU,hQ⟩ := localize_membership Q hc p
  obtain ⟨W,hW,hpW,hC⟩ := localize_membership (occurrenceSet v s)
    (fun d => (cell_topology V _ _ _ (hex d.1 d.2.1) d.2.2).1) p
  obtain ⟨Z,hZ,hpZ,hV⟩ := localize_membership
    (fun q : ↥V => ({q.val} : Set Plane)) (fun _ => isClosed_singleton) p
  obtain ⟨ε,hε,hball⟩ := Metric.isOpen_iff.mp ((hU.inter hW).inter hZ)
    p ⟨⟨hpU,hpW⟩,hpZ⟩
  let S := Metric.ball p ε \ {p}
  have hS : IsPreconnected S := punctured_ball p hε
  have havoid (x : Plane) (hx : x ∈ S) : x ∉ V := by
    intro h
    have hp' := hV ⟨x,h⟩ x (hball hx.1).2 (by simp)
    exact hx.2 (mem_singleton_iff.mpr (mem_singleton_iff.mp hp').symm)
  have htouch (d : H) : (S ∩ Q (own d)).Nonempty := by
    have hpd := endpoint_membership D V hex d.val
    have hpF := cell_boundary V hb hex d.val hpd.1.1
    rw [d.property,(hc (own d)).frontier_eq] at hpF
    have hpcl : p ∈ closure (interior (Q (own d))) := (hreg (own d)).symm ▸ hpF.1
    obtain ⟨x,hx,hxi⟩ := mem_closure_iff.mp hpcl (Metric.ball p ε)
      Metric.isOpen_ball (Metric.mem_ball_self hε)
    exact ⟨x,⟨hx,fun he => hnotint (own d) ((mem_singleton_iff.mp he) ▸ hxi)⟩,
      interior_subset hxi⟩
  have hocc (i : I) (hi : (S ∩ Q i).Nonempty) : ∃ d : H, own d = i := by
    obtain ⟨x,hx,hxi⟩ := hi
    have hpi := hQ i x (hball hx.1).1.1 hxi
    have hpF : p ∈ frontier (Q i) := by
      rw [(hc i).frontier_eq]
      exact ⟨hpi,hnotint i⟩
    obtain ⟨d,hd,hs⟩ := incident_owner D V hb hex hvmem i p hpV hpF
    exact ⟨⟨d,hs⟩,hd⟩
  have hoverlap (d e : H) (hne : d ≠ e)
      (hh : (S ∩ (Q (own d) ∩ Q (own e))).Nonempty) :
      r d = e ∨ r e = d := by
    obtain ⟨x,hx,hd,he⟩ := hh
    have hne' : own d ≠ own e := fun h => hne (hown h)
    have hxf := overlap_boundary hc hreg hdis hne' hd he
    obtain ⟨c,hci,hxc⟩ := boundary_cell_cover Q n v s V hb hex hvmem (own d) x hxf
    have hct : x ∈ occurrenceSet v s (D.twin c) := (D.twin_cell c).symm ▸ hxc
    have hownerT : (D.twin c).1 = own e := by
      have hq := cell_boundary V hb hex (D.twin c) hct
      rw [(hc (D.twin c).1).frontier_eq] at hq
      rcases htwo x (havoid x hx) (own d) (own e) (D.twin c).1 hne' hd he hq.1 with h | h
      · exact False.elim (D.twin_other c (h.trans hci.symm))
      · exact h
    have hpc := hC c x (hball hx.1).1.2 hxc
    obtain ⟨f,hf,hfc,_⟩ := outgoing_cell D V hex c p hpV hpc
    let g : H := ⟨f,hf⟩
    rcases hfc with h | h
    · have hg : g = d := hown (by change f.1 = _; rw [h,hci])
      have hr : r g = e := hown (by
        change (D.twin f).1 = _
        rw [h,hownerT])
      exact Or.inl (hg ▸ hr)
    · have hg : g = e := hown (by change f.1 = _; rw [h,hownerT])
      have hr : r g = d := hown (by
        change (D.twin f).1 = _
        rw [h,D.twin_involutive c,hci])
      exact Or.inr (hg ▸ hr)
  have hall : S ⊆ ⋃ i, Q i := by rw [hcover]; exact subset_univ _
  let aa : H := ⟨a,rfl⟩
  let bb : H := ⟨b,hab.symm⟩
  obtain ⟨m,hm⟩ := local_rotation_reaches Q S own r hinj hc hS hall hown htouch hocc hoverlap aa bb
  have hiter (k : ℕ) (d : H) : ((r^[k]) d).val =
      ((D.rho : Occurrence n s → Occurrence n s)^[k]) d.val := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply',Function.iterate_succ_apply']
      change D.rho ((r^[k]) d).val = _
      rw [ih]
  exact ⟨m,(hiter m aa).symm.trans (congrArg Subtype.val hm)⟩


/-- The retained raw witness, not a new choice of boundaries, supplies
the two-owner constraint needed for the punctured-neighborhood argument. -/
theorem original_at_most_two {A : Type*} [Fintype A]
    (X : Set Plane) (P : A → Set Plane)
    (hX : ProblemStatement.SimplePolygon X)
    (hP : ∀ i, ProblemStatement.SimplePolygon (P i))
    (hcover : (⋃ i, P i) = X)
    (hdis : Pairwise (fun i j => Disjoint (interior (P i)) (interior (P j))))
    (n : Option A → ℕ) (v : ∀ i, Fin (n i) → Plane)
    (hn : ∀ i, 3 ≤ n i) (hv : ∀ i, Function.Injective (v i))
    (hb : ∀ i, frontier (withExterior X P i) = ⋃ k, ProblemStatement.edge (v i) k)
    (hs : ∀ i k l, k ≠ l → ∀ x ∈ ProblemStatement.edge (v i) k ∩ ProblemStatement.edge (v i) l,
      (x = v i k ∨ x = v i (ProblemStatement.next k)) ∧
      (x = v i l ∨ x = v i (ProblemStatement.next l))) :
    ∀ x ∉ (Finset.univ.biUnion (fun i => Finset.univ.image (v i)) : Finset Plane),
      ∀ i j k : Option A, i ≠ j → x ∈ withExterior X P i →
      x ∈ withExterior X P j → x ∈ withExterior X P k → k = i ∨ k = j := by
  classical
  let Q := withExterior X P
  obtain ⟨hc,hreg,hall,hpair⟩ := withExterior_data X P hX hP hcover hdis
  intro x hx i j k hij hi hj hk
  have hanchor : ∃ a : A, x ∈ frontier (P a) := by
    cases i with
    | some a => exact ⟨a,overlap_boundary hc hreg hpair hij hi hj⟩
    | none =>
      cases j with
      | none => exact False.elim (hij rfl)
      | some a => exact ⟨a,overlap_boundary hc hreg hpair (Ne.symm hij) hj hi⟩
  obtain ⟨a,ha⟩ := hanchor
  obtain ⟨b,c,hbc,ho⟩ := CommonStraightChart.raw_boundaries_exactly_two Q hc hreg hpair hall
    n hn v hv hb hs x (DissectionEdgeOwners.raw_vertex_union_avoidance n v x hx)
    (some a) (hP a) ha
  rcases (ho i).mp hi with h | h <;>
    rcases (ho j).mp hj with h' | h'
  · exact False.elim (hij (h.trans h'.symm))
  · rcases (ho k).mp hk with hk' | hk'
    · exact Or.inl (hk'.trans h.symm)
    · exact Or.inr (hk'.trans h'.symm)
  · rcases (ho k).mp hk with hk' | hk'
    · exact Or.inr (hk'.trans h'.symm)
    · exact Or.inl (hk'.trans h.symm)
  · exact False.elim (hij (h.trans h'.symm))

/-- Original dissection supplies a directed witness with single-cycle
rotation at every start vertex. The count of labels is unrestricted. -/
theorem dissection_rotation {A : Type*} [Fintype A]
    (X : Set Plane) (P : A → Set Plane)
    (hX : ProblemStatement.SimplePolygon X)
    (hP : ∀ i, ProblemStatement.SimplePolygon (P i))
    (hcover : (⋃ i, P i) = X)
    (hdis : Pairwise (fun i j => Disjoint (interior (P i)) (interior (P j)))) :
    ∃ n : Option A → ℕ, ∃ v : ∀ i, Fin (n i) → Plane,
    ∃ s : ∀ i, Fin (n i) → Finset ℝ,
      (∀ i, 3 ≤ n i) ∧
      (∀ i, Function.Injective (v i)) ∧
      (∀ i, frontier (withExterior X P i) = ⋃ k, ProblemStatement.edge (v i) k) ∧
      (∀ i k l, k ≠ l → ∀ x ∈ ProblemStatement.edge (v i) k ∩ ProblemStatement.edge (v i) l,
        (x = v i k ∨ x = v i (ProblemStatement.next k)) ∧
        (x = v i l ∨ x = v i (ProblemStatement.next l))) ∧
      (∀ i k t, t ∈ s i k ↔ 0 ≤ t ∧ t ≤ 1 ∧
        edgePoint (v i k) (v i (ProblemStatement.next k)) t ∈
          (Finset.univ.biUnion (fun j => Finset.univ.image (v j)))) ∧
      ∃ D : Data n v s (withExterior X P), ∀ a b,
        D.start a = D.start b → ∃ m : ℕ,
          ((D.rho : Occurrence n s → Occurrence n s)^[m]) a = b := by
  classical
  obtain ⟨n,v,s,hn,hv,hb,hs,hex,⟨D⟩⟩ :=
    dissection_directed_cells X P hX hP hcover hdis
  obtain ⟨hc,hreg,hall,hpair⟩ := withExterior_data X P hX hP hcover hdis
  let V : Finset Plane := Finset.univ.biUnion (fun i => Finset.univ.image (v i))
  have hvmem (i : Option A) (k : Fin (n i)) : v i k ∈ V := by
    apply Finset.mem_biUnion.mpr
    exact ⟨i,Finset.mem_univ i,Finset.mem_image.mpr ⟨k,Finset.mem_univ k,rfl⟩⟩
  refine ⟨n,v,s,hn,hv,hb,hs,hex,D,?_⟩
  exact rotation_reaches D V hb hex hvmem hc hreg hpair hall
    (original_at_most_two X P hX hP hcover hdis n v hn hv hb hs)


/-- An edge-invariant vertex label is constant on the boundary of each
face. We only use the already supplied face permutation and reachability. -/
theorem face_vertex_label {L : Type*} (D : Data n v s Q)
    (label : Plane → L)
    (hstep : ∀ d, label (D.start d) = label (D.finish d))
    (i : I) (a b : FaceCell (s i)) :
    label (D.start ⟨i,a⟩) = label (D.start ⟨i,b⟩) := by
  have hnext (d : FaceCell (s i)) :
      label (D.start ⟨i,d⟩) = label (D.start ⟨i,D.face i d⟩) := by
    have h := D.phi_endpoint ⟨i,d⟩
    change D.start ⟨i,D.face i d⟩ = D.finish ⟨i,d⟩ at h
    rw [h]
    exact hstep ⟨i,d⟩
  have hiter (m : ℕ) : label (D.start ⟨i,a⟩) =
      label (D.start ⟨i,((D.face i : FaceCell (s i) → FaceCell (s i))^[m]) a⟩) := by
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [Function.iterate_succ_apply']
      exact ih.trans (hnext _)
  obtain ⟨m,hm⟩ := D.reaches i a b
  simpa only [hm] using hiter m

/-- Every face has at least one start occurrence, on the same witness. -/
theorem face_nonempty (D : Data n v s Q) (V : Finset Plane)
    (hn : ∀ i, 3 ≤ n i)
    (hb : ∀ i, frontier (Q i) = ⋃ k, ProblemStatement.edge (v i) k)
    (hex : ∀ i k t, t ∈ s i k ↔ 0 ≤ t ∧ t ≤ 1 ∧
      edgePoint (v i k) (v i (ProblemStatement.next k)) t ∈ V)
    (hvmem : ∀ i k, v i k ∈ V) (i : I) :
    Nonempty (FaceCell (s i)) := by
  have hn' : 0 < n i := by have h := hn i; omega
  let k : Fin (n i) := ⟨0,hn'⟩
  have hp : v i k ∈ frontier (Q i) := by
    rw [hb i]
    refine mem_iUnion.mpr ⟨k,?_⟩
    rw [ProblemStatement.edge,← SimplePolygonLocal.edgeSet_eq_segment]
    exact ⟨0,⟨le_refl _,zero_le_one⟩,by simp [edgePoint]⟩
  obtain ⟨⟨j,d⟩,he,_⟩ := incident_owner D V hb hex hvmem i (v i k) (hvmem i k) hp
  change j = i at he
  subst j
  exact ⟨d⟩

/-- Global raw graph connectivity in invariant-label form. No graph
quotient, spanning tree, connectivity of the interiors, or local
rotation-cycle theorem is required. -/
theorem vertex_label_constant [Fintype I] {L : Type*} (D : Data n v s Q)
    (V : Finset Plane)
    (hn : ∀ i, 3 ≤ n i)
    (hb : ∀ i, frontier (Q i) = ⋃ k, ProblemStatement.edge (v i) k)
    (hex : ∀ i k t, t ∈ s i k ↔ 0 ≤ t ∧ t ≤ 1 ∧
      edgePoint (v i k) (v i (ProblemStatement.next k)) t ∈ V)
    (hvmem : ∀ i k, v i k ∈ V)
    (hc : ∀ i, IsClosed (Q i))
    (hreg : ∀ i, closure (interior (Q i)) = Q i)
    (hdis : Pairwise (fun i j => Disjoint (interior (Q i)) (interior (Q j))))
    (hcover : (⋃ i, Q i) = univ)
    (htwo : ∀ x ∉ V, ∀ i j k, i ≠ j → x ∈ Q i → x ∈ Q j → x ∈ Q k →
      k = i ∨ k = j)
    (label : Plane → L)
    (hstep : ∀ d, label (D.start d) = label (D.finish d))
    (a b : Occurrence n s) :
    label (D.start a) = label (D.start b) := by
  classical
  let f (i : I) : FaceCell (s i) :=
    Classical.choice (face_nonempty D V hn hb hex hvmem i)
  let c (i : I) := label (D.start ⟨i,f i⟩)
  have hcval (d : Occurrence n s) : c d.1 = label (D.start d) :=
    face_vertex_label D label hstep d.1 (f d.1) d.2
  have htouched (i : I) : ((univ : Set Plane) ∩ Q i).Nonempty := by
    let d : Occurrence n s := ⟨i,f i⟩
    have h := cell_boundary V hb hex d (endpoint_membership D V hex d).1.1
    rw [(hc i).frontier_eq] at h
    exact ⟨D.start d,mem_univ _,h.1⟩
  have hcompat (i j : I) (x : Plane) (_ : x ∈ (univ : Set Plane))
      (hi : x ∈ Q i) (hj : x ∈ Q j) : c i = c j := by
    by_cases hij : i = j
    · rw [hij]
    have hxi := overlap_boundary hc hreg hdis hij hi hj
    have hxj := overlap_boundary hc hreg hdis (Ne.symm hij) hj hi
    by_cases hxV : x ∈ V
    · obtain ⟨d,hd,hxd⟩ := incident_owner D V hb hex hvmem i x hxV hxi
      obtain ⟨e,he,hxe⟩ := incident_owner D V hb hex hvmem j x hxV hxj
      have h1 := hcval d
      have h2 := hcval e
      rw [hd,hxd] at h1
      rw [he,hxe] at h2
      exact h1.trans h2.symm
    · obtain ⟨d,hd,hxd⟩ := boundary_cell_cover Q n v s V hb hex hvmem i x hxi
      have ht : x ∈ occurrenceSet v s (D.twin d) := (D.twin_cell d).symm ▸ hxd
      have htQ := cell_boundary V hb hex (D.twin d) ht
      rw [(hc (D.twin d).1).frontier_eq] at htQ
      have he : (D.twin d).1 = j := by
        rcases htwo x hxV i j (D.twin d).1 hij hi hj htQ.1 with h | h
        · exact False.elim (D.twin_other d (h.trans hd.symm))
        · exact h
      have h1 := hcval d
      have h2 := hcval (D.twin d)
      rw [hd] at h1
      have hrev : D.start (D.twin d) = D.finish d := (D.twin_reverse d).1
      rw [he,hrev] at h2
      exact h1.trans ((hstep d).trans h2.symm)
  have hall : (univ : Set Plane) ⊆ ⋃ i, Q i := by
    rw [hcover]
  have he := FiniteClosedCover.label_constant univ Q c
    (isPreconnected_univ : IsPreconnected (univ : Set Plane))
    hc hall hcompat (htouched a.1) (htouched b.1)
  exact (hcval a).symm.trans (he.trans (hcval b))

/-- The invariant-label theorem yields reachability between any two
geometric start vertices by the actual directed cells. Twin reversal
is not required as a separate graph symmetry axiom. -/
theorem vertex_reachable [Fintype I] (D : Data n v s Q)
    (V : Finset Plane)
    (hn : ∀ i, 3 ≤ n i)
    (hb : ∀ i, frontier (Q i) = ⋃ k, ProblemStatement.edge (v i) k)
    (hex : ∀ i k t, t ∈ s i k ↔ 0 ≤ t ∧ t ≤ 1 ∧
      edgePoint (v i k) (v i (ProblemStatement.next k)) t ∈ V)
    (hvmem : ∀ i k, v i k ∈ V)
    (hc : ∀ i, IsClosed (Q i))
    (hreg : ∀ i, closure (interior (Q i)) = Q i)
    (hdis : Pairwise (fun i j => Disjoint (interior (Q i)) (interior (Q j))))
    (hcover : (⋃ i, Q i) = univ)
    (htwo : ∀ x ∉ V, ∀ i j k, i ≠ j → x ∈ Q i → x ∈ Q j → x ∈ Q k →
      k = i ∨ k = j)
    (a b : Occurrence n s) :
    Relation.ReflTransGen
      (fun p q : Plane => ∃ d, D.start d = p ∧ D.finish d = q)
      (D.start a) (D.start b) := by
  let E (p q : Plane) : Prop := ∃ d, D.start d = p ∧ D.finish d = q
  let label (p : Plane) : Prop := Relation.ReflTransGen E (D.start a) p
  have hstep (d : Occurrence n s) : label (D.start d) = label (D.finish d) := by
    apply propext
    constructor
    · intro h
      exact h.tail ⟨d,rfl,rfl⟩
    · intro h
      exact h.tail ⟨D.twin d,(D.twin_reverse d).1,(D.twin_reverse d).2⟩
  have h := vertex_label_constant D V hn hb hex hvmem hc hreg hdis hcover htwo label hstep a b
  change label (D.start b)
  rw [← h]


/-- Every common raw vertex is a start of an actual refined occurrence,
and every such start is a common raw vertex. -/
theorem start_range_eq [Fintype I] (D : Data n v s Q)
    (hb : ∀ i, frontier (Q i) = ⋃ k, ProblemStatement.edge (v i) k)
    (hex : ∀ i k t, t ∈ s i k ↔ 0 ≤ t ∧ t ≤ 1 ∧
      edgePoint (v i k) (v i (ProblemStatement.next k)) t ∈
        (Finset.univ.biUnion (fun j => Finset.univ.image (v j)))) :
    Set.range D.start =
      (↑(Finset.univ.biUnion (fun j => Finset.univ.image (v j))) : Set Plane) := by
  classical
  let V : Finset Plane := Finset.univ.biUnion (fun j => Finset.univ.image (v j))
  have hvmem (i : I) (k : Fin (n i)) : v i k ∈ V := by
    apply Finset.mem_biUnion.mpr
    exact ⟨i,Finset.mem_univ _,Finset.mem_image.mpr ⟨k,Finset.mem_univ _,rfl⟩⟩
  ext p
  constructor
  · rintro ⟨d,rfl⟩
    exact (endpoint_membership D V hex d).1.2
  · intro hp
    change p ∈ V at hp
    obtain ⟨i,_,hi⟩ := Finset.mem_biUnion.mp hp
    obtain ⟨k,_,hk⟩ := Finset.mem_image.mp hi
    have hpf : p ∈ frontier (Q i) := by
      rw [← hk,hb i]
      refine mem_iUnion.mpr ⟨k,?_⟩
      rw [ProblemStatement.edge,← SimplePolygonLocal.edgeSet_eq_segment]
      exact ⟨0,⟨le_refl _,zero_le_one⟩,by simp [edgePoint]⟩
    obtain ⟨d,_,hd⟩ := incident_owner D V hb hex hvmem i p hp hpf
    exact ⟨d,hd⟩

/-- W1 connectivity interface: the original geometry gives a single
directed witness with both local rotation and global vertex reachability.
The same raw vertex set is exactly the range of its start map. -/
theorem dissection_connected {A : Type*} [Fintype A]
    (X : Set Plane) (P : A → Set Plane)
    (hX : ProblemStatement.SimplePolygon X)
    (hP : ∀ i, ProblemStatement.SimplePolygon (P i))
    (hcover : (⋃ i, P i) = X)
    (hdis : Pairwise (fun i j => Disjoint (interior (P i)) (interior (P j)))) :
    ∃ n : Option A → ℕ, ∃ v : ∀ i, Fin (n i) → Plane,
    ∃ s : ∀ i, Fin (n i) → Finset ℝ,
      (∀ i, 3 ≤ n i) ∧
      (∀ i, Function.Injective (v i)) ∧
      (∀ i, frontier (withExterior X P i) = ⋃ k, ProblemStatement.edge (v i) k) ∧
      (∀ i k l, k ≠ l → ∀ x ∈ ProblemStatement.edge (v i) k ∩ ProblemStatement.edge (v i) l,
        (x = v i k ∨ x = v i (ProblemStatement.next k)) ∧
        (x = v i l ∨ x = v i (ProblemStatement.next l))) ∧
      (∀ i k t, t ∈ s i k ↔ 0 ≤ t ∧ t ≤ 1 ∧
        edgePoint (v i k) (v i (ProblemStatement.next k)) t ∈
          (Finset.univ.biUnion (fun j => Finset.univ.image (v j)))) ∧
      ∃ D : Data n v s (withExterior X P),
        Set.range D.start =
          (↑(Finset.univ.biUnion (fun j => Finset.univ.image (v j))) : Set Plane) ∧
        (∀ a b, D.start a = D.start b → ∃ m : ℕ,
          ((D.rho : Occurrence n s → Occurrence n s)^[m]) a = b) ∧
        (∀ a b, Relation.ReflTransGen
          (fun p q : Plane => ∃ d, D.start d = p ∧ D.finish d = q)
          (D.start a) (D.start b)) := by
  classical
  obtain ⟨n,v,s,hn,hv,hb,hs,hex,D,hrot⟩ :=
    dissection_rotation X P hX hP hcover hdis
  obtain ⟨hc,hreg,hall,hpair⟩ := withExterior_data X P hX hP hcover hdis
  let V : Finset Plane := Finset.univ.biUnion (fun i => Finset.univ.image (v i))
  have hvmem (i : Option A) (k : Fin (n i)) : v i k ∈ V := by
    apply Finset.mem_biUnion.mpr
    exact ⟨i,Finset.mem_univ i,Finset.mem_image.mpr ⟨k,Finset.mem_univ k,rfl⟩⟩
  refine ⟨n,v,s,hn,hv,hb,hs,hex,D,start_range_eq D hb hex,hrot,?_⟩
  exact vertex_reachable D V hn hb hex hvmem hc hreg hpair hall
    (original_at_most_two X P hX hP hcover hdis n v hn hv hb hs)

end
end PolygonDissection.CellIncidence
end

section
-- Source: PolygonDissection/Research/RowGraph/SelfReturns.lean
-- import hoisted: import PolygonDissection.Research.RowGraph.ShoreAccount

/-! # Restricting the same-gap condition to one block -/
namespace PolygonDissection.Research.RowGraph
open Equiv Equiv.Perm LeafPairTransport Finset
open scoped Classical BigOperators
noncomputable section

namespace Wiring
variable {I : Type*} [Fintype I] (W : Wiring I)

/-- If a path returns to this shore, its two ends belong to
the very same side. -/
def SelfReturns (k : Bool) := ∀ d e, W.join d = d → W.join e = e →
  W.kind d.1 = k → W.kind e.1 = k → W.cut.cls d = W.cut.cls e → W.node d = W.node e

omit [Fintype I] in
theorem SelfReturns.restrict {W : Wiring I} {k : Bool} (h : W.SelfReturns k) (b : W.Block) :
    (W.part b).SelfReturns k := by
  intro d e a t i j eq
  have n (z) : W.node (W.includePort b z) = ((W.part b).node z).val := by
    obtain ⟨u,v⟩ := z
    cases v <;> rfl
  have r := h (W.includePort b d) (W.includePort b e)
    (by rw [← W.include_link,a]) (by rw [← W.include_link,t]) i j
    (congrArg (W.pieceClass b) eq)
  rw [n,n] at r
  exact Subtype.ext r

end Wiring

end
end PolygonDissection.Research.RowGraph
end

section
-- Source: PolygonDissection/CellAngleArc.lean
-- import hoisted: import PolygonDissection.CellIncidence

/-! Local angular arc supply, using the existing raw cells and left-side
germs. No angular sector chart is rebuilt. Draft, not yet checked. -/
namespace PolygonDissection.CellAngleArc
open Set
open AffineSectorTransport GeometricSubdivision LocalPolygonGeometry
open CellOwnerWitness CellFaceOrder CellOrientation DirectedCells CellIncidence
open RegularClosedFromSectors

noncomputable section

theorem edgePoint_subsegment (a b : Plane) (u w t : ℝ) :
    edgePoint (edgePoint a b u) (edgePoint a b w) t =
      edgePoint a b (u+t*(w-u)) := by
  apply Prod.ext <;> dsimp [edgePoint] <;> ring

theorem inside_parameter (u w t : ℝ) (hu : 0≤u) (hw : w≤1)
    (huw : u<w) (ht : 0<t) (ht1 : t<1) :
    0<u+t*(w-u) ∧ u+t*(w-u)<1 := by
  have hpos := mul_pos ht (sub_pos.mpr huw)
  have hrest := mul_pos (sub_pos.mpr ht1) (sub_pos.mpr huw)
  constructor <;> nlinarith

variable {I : Type*} [Fintype I] {n : I → ℕ}
  {v : ∀ i, Fin (n i) → Plane} {s : ∀ i, Fin (n i) → Finset ℝ}
  {Q : I → Set Plane}

/-- The stored directed midpoint germ and the already proved raw edge
side constancy supply the same germ at every strict cell parameter.
This is a statement about the existing D, not a new choice of its
orientation. -/
theorem directed_left_all (D : Data n v s Q) (V : Finset Plane)
    (hn : ∀ i, 3≤n i) (hv : ∀ i, Function.Injective (v i))
    (hb : ∀ i, frontier (Q i)=⋃ k, ProblemStatement.edge (v i) k)
    (hs : ∀ i k l, k≠l → ∀ x ∈ ProblemStatement.edge (v i) k ∩
        ProblemStatement.edge (v i) l,
        (x=v i k ∨ x=v i (ProblemStatement.next k)) ∧
        (x=v i l ∨ x=v i (ProblemStatement.next l)))
    (hex : ∀ i k t, t∈s i k ↔ 0≤t ∧ t≤1 ∧
      edgePoint (v i k) (v i (ProblemStatement.next k)) t∈V)
    (hc : ∀ i, IsClosed (Q i))
    (hreg : ∀ i, closure (interior (Q i))=Q i)
    (d : Occurrence n s) (t : ℝ) (ht : 0<t) (ht1 : t<1) :
    SideAt (Q d.1) (D.start d) (D.finish d)
      (edgePoint (D.start d) (D.finish d) t) true := by
  let a := v d.1 d.2.1
  let b := v d.1 (ProblemStatement.next d.2.1)
  let u := lower d.2.2
  let w := upper d.2.2
  have huw : u<w := d.2.2.property.1
  have hu : 0≤u := ((hex d.1 d.2.1 u).mp d.2.2.val.1.property).1
  have hw : w≤1 := ((hex d.1 d.2.1 w).mp d.2.2.val.2.property).2.1
  obtain ⟨l,hl⟩ := raw_edge_side (Q d.1) (v d.1)
    (hn d.1) (hv d.1) (hb d.1) (hs d.1) (hc d.1) (hreg d.1) d.2.1
  have hbase (z : ℝ) (hz : 0<z) (hz1 : z<1) :
      SideAt (Q d.1) (edgePoint a b u) (edgePoint a b w)
        (edgePoint (edgePoint a b u) (edgePoint a b w) z) l := by
    rw [edgePoint_subsegment]
    have hpar := inside_parameter u w z hu hw huw hz hz1
    exact sideAt_subsegment (Q d.1) a b _ u w huw l
      (hl _ hpar.1 hpar.2)
  have hm : SideAt (Q d.1) (D.start d) (D.finish d)
      (edgePoint (D.start d) (D.finish d) (1/2)) true :=
    D.left_germ d.1 d.2
  have hne : D.start d≠D.finish d := D.nondegenerate d.1 d.2
  cases h : D.forward d.1
  · have hstart : D.start d=edgePoint a b w := by
      simp [Data.start,directedStart,h,endPoint,a,b,w]
    have hfinish : D.finish d=edgePoint a b u := by
      simp [Data.finish,directedEnd,h,startPoint,keyPoint,startKey,a,b,u]
    rw [hstart,hfinish] at hm hne ⊢
    have hrev (z : ℝ) (hz : 0<z) (hz1 : z<1) :
        SideAt (Q d.1) (edgePoint a b w) (edgePoint a b u)
          (edgePoint (edgePoint a b w) (edgePoint a b u) z) (!l) := by
      have hh := sideAt_reverse (Q d.1) (edgePoint a b u) (edgePoint a b w)
        _ l (hbase (1-z) (by linarith) (by linarith))
      have he : edgePoint (edgePoint a b u) (edgePoint a b w) (1-z) =
          edgePoint (edgePoint a b w) (edgePoint a b u) z := by
        apply Prod.ext <;> dsimp [edgePoint] <;> ring
      rwa [he] at hh
    have he := sideAt_unique (Q d.1) _ _ (1/2) hne (!l) true
      (hrev _ (by norm_num) (by norm_num)) hm
    rw [← he]
    exact hrev t ht ht1
  · have hstart : D.start d=edgePoint a b u := by
      simp [Data.start,directedStart,h,startPoint,keyPoint,startKey,a,b,u]
    have hfinish : D.finish d=edgePoint a b w := by
      simp [Data.finish,directedEnd,h,endPoint,a,b,w]
    rw [hstart,hfinish] at hm hne ⊢
    have he := sideAt_unique (Q d.1) _ _ (1/2) hne l true
      (hbase _ (by norm_num) (by norm_num)) hm
    rw [← he]
    exact hbase t ht ht1

/-- The open arc lies in the piece if it avoids the frontier and
starts on its left side. The parameterization may be any continuous
curve; in application it is a small circle through the outgoing ray.
No distinction between acute, reflex, and flat sectors is needed. -/
theorem arc_inside (P : Set Plane) (a b : Plane) (γ : ℝ → Plane) (θ : ℝ)
    (hc : IsClosed P) (hγ : Continuous γ) (hθ : 0<θ)
    (hleft : SideAt P a b (γ 0) true)
    (havoid : ∀ t, 0<t → t<θ → γ t∉frontier P)
    (hpositive : ∀ t, 0<t → t<θ → t<1 → 0<signedLine a b (γ t)) :
    ∀ t, 0<t → t<θ → γ t∈interior P := by
  let S := γ '' Ioo (0:ℝ) θ
  have hS : IsPreconnected S := isPreconnected_Ioo.image _ hγ.continuousOn
  have hdis : Disjoint S (frontier P) := by
    apply Set.disjoint_left.mpr
    rintro x ⟨t,ht,rfl⟩ hx
    exact havoid t ht.1 ht.2 hx
  obtain ⟨U,hU,h0,hside⟩ := hleft
  have h0' : (0:ℝ)∈γ ⁻¹' U := h0
  obtain ⟨e,he,heU⟩ := Metric.isOpen_iff.mp (hU.preimage hγ) 0 h0'
  let t := min (e/2) (min (θ/2) (1/2:ℝ))
  have ht : 0<t := lt_min (by linarith) (lt_min (by linarith) (by norm_num))
  have hte : t<e := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have htθ : t<θ := lt_of_le_of_lt
    ((min_le_right _ _).trans (min_le_left _ _)) (by linarith)
  have ht1 : t<1 := lt_of_le_of_lt
    ((min_le_right _ _).trans (min_le_right _ _)) (by norm_num)
  have htU : γ t∈U := by
    apply heU
    rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_pos ht]
    exact hte
  have htI : γ t∈interior P := (hside _ htU).mpr (hpositive _ ht htθ ht1)
  rcases side_dichotomy P S hc hS hdis with hin|hout
  · intro z hz hzθ
    exact hin ⟨z,⟨hz,hzθ⟩,rfl⟩
  · exact (hout ⟨t,⟨ht,htθ⟩,rfl⟩ (interior_subset htI)).elim

/-- An interior point of one region is on no raw boundary cell,
including its own. This is the geometric no-intervening-ray
consequence once an open angular arc has been shown interior. -/
theorem interior_avoids_raw (V : Finset Plane)
    (hb : ∀ i, frontier (Q i)=⋃ k, ProblemStatement.edge (v i) k)
    (hex : ∀ i k t, t∈s i k ↔ 0≤t ∧ t≤1 ∧
      edgePoint (v i k) (v i (ProblemStatement.next k)) t∈V)
    (hc : ∀ i, IsClosed (Q i))
    (hreg : ∀ i, closure (interior (Q i))=Q i)
    (hdis : Pairwise (fun i j => Disjoint (interior (Q i)) (interior (Q j))))
    (i : I) (x : Plane) (hx : x∈interior (Q i)) (d : Occurrence n s) :
    x∉occurrenceSet v s d := by
  intro hd
  have hf := cell_boundary V hb hex d hd
  by_cases he : d.1=i
  · rw [he,(hc i).frontier_eq] at hf
    exact hf.2 hx
  · have hm := hf
    rw [(hc d.1).frontier_eq] at hm
    have hh := overlap_boundary (Q := Q) hc hreg hdis
      (Ne.symm he) (interior_subset hx) hm.1
    rw [(hc i).frontier_eq] at hh
    exact hh.2 hx

end
end PolygonDissection.CellAngleArc
end

section
-- Source: PolygonDissection/CellEdgeGraph.lean
-- Modified for Lean 4.32.2 by the RegularJordan port; upstream 757b4a18, Apache-2.0.
-- import hoisted: import PolygonDissection.CellIncidence
-- import hoisted: import PolygonDissection.RayParityPlane
-- import hoisted: import PolygonDissection.ReducedIncidence

/-! Actual undirected cells, selected by one nonvertical shear.
No quotient, extra orientation choice, or additional geometric hypothesis
is used by `dissection_edge_graph`. -/

open Set
namespace PolygonDissection.CellEdgeGraph
open AffineSectorTransport GeometricSubdivision LocalPolygonGeometry
open CellOwnerWitness CellFaceOrder DirectedCells CellIncidence RayParityPlane
noncomputable section

variable {I : Type*} {n : I → ℕ} {v : ∀ i, Fin (n i) → Plane}
  {s : ∀ i, Fin (n i) → Finset ℝ} {Q : I → Set Plane}

theorem edgePoint_interpolate (a b : Plane) (l u t : ℝ) :
    edgePoint (edgePoint a b l) (edgePoint a b u) t =
      edgePoint a b (l + (u-l)*t) := by
  ext <;> simp only [edgePoint] <;> ring

theorem cell_support (a b : Plane) {T : Finset ℝ} (d : ParamCell T) :
    cellSet a b d = edgeSet (edgePoint a b (lower d)) (edgePoint a b (upper d)) := by
  have hpos : 0 < upper d - lower d := sub_pos.mpr d.property.1
  ext p
  constructor
  · rintro ⟨t,ht,rfl⟩
    refine ⟨(t-lower d)/(upper d-lower d),⟨?_,?_⟩,?_⟩
    · exact div_nonneg (sub_nonneg.mpr ht.1) hpos.le
    · apply (div_le_one hpos).mpr
      linarith [ht.2]
    · rw [edgePoint_interpolate]
      congr 1
      field_simp [ne_of_gt hpos] <;> try ring
  · rintro ⟨t,ht,rfl⟩
    rw [edgePoint_interpolate]
    refine ⟨lower d + (upper d-lower d)*t,⟨?_,?_⟩,rfl⟩
    · nlinarith [mul_nonneg hpos.le ht.1]
    · nlinarith [mul_nonneg hpos.le (sub_nonneg.mpr ht.2)]

theorem occurrence_support (D : Data n v s Q) (d : Occurrence n s) :
    occurrenceSet v s d = edgeSet (D.start d) (D.finish d) := by
  have h := cell_support (v d.1 d.2.1) (v d.1 (ProblemStatement.next d.2.1)) d.2.2
  change cellSet _ _ _ = _
  rw [h]
  cases hb : D.forward d.1 <;>
    simp only [Data.start,Data.finish,directedStart,directedEnd,hb,Bool.false_eq_true,
      if_false,if_true,startPoint,keyPoint,startKey,endPoint]
  rw [SimplePolygonLocal.edgeSet_eq_segment,SimplePolygonLocal.edgeSet_eq_segment,
    segment_symm]

/-- At a nonvertex point, the original simple boundary and exact raw
subdivision determine a unique occurrence of any fixed owner. -/
theorem same_owner_eq (V : Finset Plane)
    (hn : ∀ i, 3 ≤ n i) (hv : ∀ i, Function.Injective (v i))
    (hs : ∀ i k l, k ≠ l → ∀ x ∈ ProblemStatement.edge (v i) k ∩ ProblemStatement.edge (v i) l,
      (x = v i k ∨ x = v i (ProblemStatement.next k)) ∧
      (x = v i l ∨ x = v i (ProblemStatement.next l)))
    (hex : ∀ i k t, t ∈ s i k ↔ 0 ≤ t ∧ t ≤ 1 ∧
      edgePoint (v i k) (v i (ProblemStatement.next k)) t ∈ V)
    (hvmem : ∀ i k, v i k ∈ V)
    (a b : Occurrence n s) (hown : a.1 = b.1)
    (p : Plane) (hp : p ∉ V)
    (ha : p ∈ occurrenceSet v s a) (hb : p ∈ occurrenceSet v s b) : a = b := by
  rcases a with ⟨i,k,a⟩
  rcases b with ⟨j,l,b⟩
  change i = j at hown
  subst j
  have hraw (k : Fin (n i)) (d : ParamCell (s i k))
      (hd : p ∈ cellSet (v i k) (v i (ProblemStatement.next k)) d) :
      p ∈ ProblemStatement.edge (v i) k := by
    rw [ProblemStatement.edge,← SimplePolygonLocal.edgeSet_eq_segment]
    exact cell_subset_edge V _ _ _ (hex i k) d hd
  have hkl : k = l := by
    by_contra he
    rcases (hs i k l he p ⟨hraw k a ha,hraw l b hb⟩).1 with h | h
    · exact hp (h ▸ hvmem i k)
    · exact hp (h ▸ hvmem i (ProblemStatement.next k))
  subst l
  have hne : v i k ≠ v i (ProblemStatement.next k) :=
    fun h => SimplePolygonLocal.next_ne_self (hn i) k ((hv i h).symm)
  obtain ⟨d,_,hd⟩ := unique_cell_on_raw V _ _ hne (s i k) (hex i k)
    (hvmem i k) (hvmem i (ProblemStatement.next k)) p
    (cell_subset_edge V _ _ _ (hex i k) a ha) hp
  have he : a = b := (hd a ha).trans (hd b hb).symm
  subst b
  rfl

theorem twin_start (D : Data n v s Q) (d : Occurrence n s) :
    D.start (D.twin d) = D.finish d := (D.twin_reverse d).1

theorem twin_finish (D : Data n v s Q) (d : Occurrence n s) :
    D.finish (D.twin d) = D.start d := (D.twin_reverse d).2

abbrev Edge (D : Data n v s Q) (c : ℝ) :=
  {d : Occurrence n s // shearX c (D.start d) < shearX c (D.finish d)}

variable (D : Data n v s Q) (c : ℝ)
  (hnv : ∀ d, shearX c (D.start d) ≠ shearX c (D.finish d))

theorem midpoint_off_vertices (V : Finset Plane)
    (hex : ∀ i k t, t ∈ s i k ↔ 0 ≤ t ∧ t ≤ 1 ∧
      edgePoint (v i k) (v i (ProblemStatement.next k)) t ∈ V)
    (d : Occurrence n s) : edgePoint (D.start d) (D.finish d) (1/2) ∉ V := by
  let p := edgePoint (D.start d) (D.finish d) (1/2)
  have hmem : p ∈ occurrenceSet v s d := by
    rw [occurrence_support]
    exact ⟨1/2,⟨by norm_num,by norm_num⟩,rfl⟩
  intro hp
  have h : p ∈ occurrenceSet v s d ∩ (V : Set Plane) := ⟨hmem,hp⟩
  rw [cell_endpoints D V hex d] at h
  have hinj := edgePoint_injective (D.start d) (D.finish d) (D.nondegenerate d.1 d.2)
  rcases mem_insert_iff.mp h with h | h
  · have ht : (1/2 : ℝ) = 0 := hinj (by simpa [edgePoint,p] using h)
    norm_num at ht
  · have ht : (1/2 : ℝ) = 1 := hinj (by
      simpa [edgePoint,p] using mem_singleton_iff.mp h)
    norm_num at ht

/-- Pointwise ownership and per-owner uniqueness identify the two
occurrences through every nonvertex point. No segment intersection
classification or further noncrossing premise is needed. -/
theorem meeting_eq (V : Finset Plane)
    (hn : ∀ i, 3 ≤ n i) (hv : ∀ i, Function.Injective (v i))
    (hb : ∀ i, frontier (Q i) = ⋃ k, ProblemStatement.edge (v i) k)
    (hs : ∀ i k l, k ≠ l → ∀ x ∈ ProblemStatement.edge (v i) k ∩ ProblemStatement.edge (v i) l,
      (x = v i k ∨ x = v i (ProblemStatement.next k)) ∧
      (x = v i l ∨ x = v i (ProblemStatement.next l)))
    (hex : ∀ i k t, t ∈ s i k ↔ 0 ≤ t ∧ t ≤ 1 ∧
      edgePoint (v i k) (v i (ProblemStatement.next k)) t ∈ V)
    (hvmem : ∀ i k, v i k ∈ V) (hc : ∀ i, IsClosed (Q i))
    (htwo : ∀ x ∉ V, ∀ i j k, i ≠ j → x ∈ Q i → x ∈ Q j → x ∈ Q k →
      k = i ∨ k = j)
    (a b : Occurrence n s) (p : Plane) (hp : p ∉ V)
    (ha : p ∈ occurrenceSet v s a) (hb' : p ∈ occurrenceSet v s b) :
    b = a ∨ b = D.twin a := by
  have hmem (d : Occurrence n s) (hd : p ∈ occurrenceSet v s d) : p ∈ Q d.1 := by
    have h := cell_boundary V hb hex d hd
    rw [(hc d.1).frontier_eq] at h
    exact h.1
  have ht : p ∈ occurrenceSet v s (D.twin a) := (D.twin_cell a).symm ▸ ha
  rcases htwo p hp a.1 (D.twin a).1 b.1 (D.twin_other a).symm
      (hmem a ha) (hmem (D.twin a) ht) (hmem b hb') with he | he
  · exact Or.inl (same_owner_eq V hn hv hs hex hvmem b a he p hp hb' ha)
  · exact Or.inr (same_owner_eq V hn hv hs hex hvmem b (D.twin a) he p hp hb' ht)

theorem midpoint_off_other (V : Finset Plane)
    (hn : ∀ i, 3 ≤ n i) (hv : ∀ i, Function.Injective (v i))
    (hb : ∀ i, frontier (Q i) = ⋃ k, ProblemStatement.edge (v i) k)
    (hs : ∀ i k l, k ≠ l → ∀ x ∈ ProblemStatement.edge (v i) k ∩ ProblemStatement.edge (v i) l,
      (x = v i k ∨ x = v i (ProblemStatement.next k)) ∧
      (x = v i l ∨ x = v i (ProblemStatement.next l)))
    (hex : ∀ i k t, t ∈ s i k ↔ 0 ≤ t ∧ t ≤ 1 ∧
      edgePoint (v i k) (v i (ProblemStatement.next k)) t ∈ V)
    (hvmem : ∀ i k, v i k ∈ V) (hc : ∀ i, IsClosed (Q i))
    (htwo : ∀ x ∉ V, ∀ i j k, i ≠ j → x ∈ Q i → x ∈ Q j → x ∈ Q k →
      k = i ∨ k = j)
    (e f : Edge D c) (hne : f ≠ e) :
    edgePoint (D.start e.val) (D.finish e.val) (1/2) ∉
      edgeSet (D.start f.val) (D.finish f.val) := by
  let p := edgePoint (D.start e.val) (D.finish e.val) (1/2)
  have he : p ∈ occurrenceSet v s e.val := by
    rw [occurrence_support]
    exact ⟨1/2,⟨by norm_num,by norm_num⟩,rfl⟩
  intro hf
  rw [← occurrence_support] at hf
  rcases meeting_eq D V hn hv hb hs hex hvmem hc htwo e.val f.val p
      (midpoint_off_vertices D V hex e.val) he hf with h | h
  · exact hne (Subtype.ext h)
  · have hpos := f.property
    rw [h,twin_start D e.val,twin_finish D e.val] at hpos
    exact (not_lt_of_gt e.property) hpos

def rep (hnv : ∀ d, shearX c (D.start d) ≠ shearX c (D.finish d)) (d : Occurrence n s) : Edge D c := by
  classical
  by_cases h : shearX c (D.start d) < shearX c (D.finish d)
  · exact ⟨d,h⟩
  · exact ⟨D.twin d, by
      rw [twin_start D d,twin_finish D d]
      exact lt_of_le_of_ne (le_of_not_gt h) (hnv d).symm⟩

theorem rep_positive (e : Edge D c) : rep D c hnv e.val = e := by
  apply Subtype.ext
  simp [rep,e.property]

theorem rep_twin (d : Occurrence n s) :
    rep D c hnv (D.twin d) = rep D c hnv d := by
  apply Subtype.ext
  have hrev : D.start (D.twin d) = D.finish d ∧ D.finish (D.twin d) = D.start d := D.twin_reverse d
  by_cases h : shearX c (D.start d) < shearX c (D.finish d)
  · have ht : ¬ shearX c (D.start (D.twin d)) < shearX c (D.finish (D.twin d)) := by
      rw [hrev.1,hrev.2]
      exact not_lt_of_gt h
    simp [rep,h,ht,D.twin_involutive d]
  · have ht : shearX c (D.start (D.twin d)) < shearX c (D.finish (D.twin d)) := by
      rw [hrev.1,hrev.2]
      exact lt_of_le_of_ne (le_of_not_gt h) (hnv d).symm
    simp [rep,h,ht]

/-- Exactly two darts per selected edge, with the original twin as reversal. -/
def dartEquiv (hnv : ∀ d, shearX c (D.start d) ≠ shearX c (D.finish d)) : Edge D c × Bool ≃ Occurrence n s where
  toFun p := if p.2 then D.twin p.1.val else p.1.val
  invFun d := (rep D c hnv d, decide (¬ shearX c (D.start d) < shearX c (D.finish d)))
  left_inv := by
    rintro ⟨e,b⟩
    cases b
    · simp [rep,e.property]
    · have ht : ¬ shearX c (D.start (D.twin e.val)) <
          shearX c (D.finish (D.twin e.val)) := by
        rw [twin_start D e.val,twin_finish D e.val]
        exact not_lt_of_gt e.property
      simp [ht,rep_twin,rep_positive]
  right_inv := by
    intro d
    by_cases h : shearX c (D.start d) < shearX c (D.finish d)
    · simp [rep,h]
    · simp [rep,h,D.twin_involutive d]

variable (V : Finset Plane)
  (hends : ∀ d, D.start d ∈ V ∧ D.finish d ∈ V)

def source (e : Edge D c) : ↥V := ⟨D.start e.val,(hends e.val).1⟩
def target (e : Edge D c) : ↥V := ⟨D.finish e.val,(hends e.val).2⟩

include hnv in
theorem step_adj (d : Occurrence n s) :
    ReducedIncidence.Adj (source D c V hends) (target D c V hends)
      ⟨D.start d,(hends d).1⟩ ⟨D.finish d,(hends d).2⟩ := by
  refine ⟨rep D c hnv d,?_⟩
  by_cases h : shearX c (D.start d) < shearX c (D.finish d)
  · left
    constructor <;> apply Subtype.ext <;> simp [source,target,rep,h]
  · right
    constructor <;> apply Subtype.ext
    · simpa [source,rep,h] using twin_start D d
    · simpa [target,rep,h] using twin_finish D d

include hnv in
/-- Lift the checked whole-plane connectivity to the actual finite vertices. -/
theorem connected
    (hrange : Set.range D.start = (V : Set Plane))
    (hreach : ∀ a b, Relation.ReflTransGen
      (fun p q : Plane => ∃ d, D.start d = p ∧ D.finish d = q)
      (D.start a) (D.start b)) (a b : ↥V) :
    Relation.ReflTransGen
      (ReducedIncidence.Adj (source D c V hends) (target D c V hends)) a b := by
  have lift (p q : Plane) (hp : p ∈ V) (hq : q ∈ V)
      (h : Relation.ReflTransGen
        (fun p q : Plane => ∃ d, D.start d = p ∧ D.finish d = q) p q) :
      Relation.ReflTransGen
        (ReducedIncidence.Adj (source D c V hends) (target D c V hends))
        ⟨p,hp⟩ ⟨q,hq⟩ := by
    induction h with
    | refl => exact .refl
    | @tail q z _ hz ih =>
      obtain ⟨d,hd,hz⟩ := hz
      have hq' : q ∈ V := hd ▸ (hends d).1
      have hs := step_adj D c hnv V hends d
      have he : ReducedIncidence.Adj (source D c V hends) (target D c V hends)
          ⟨q,hq'⟩ ⟨z,hq⟩ := by simpa only [hd,hz] using hs
      exact (ih hq').tail he
  obtain ⟨d,hd⟩ := (hrange.symm ▸ a.property : a.val ∈ Set.range D.start)
  obtain ⟨e,he⟩ := (hrange.symm ▸ b.property : b.val ∈ Set.range D.start)
  exact lift a.val b.val a.property b.property (hd ▸ he ▸ hreach d e)

/-- One theorem from the original simple dissection to ordered finite
edges and a connected finite graph, retaining the same directed witness. -/
theorem dissection_edge_graph {A : Type*} [Fintype A]
    (X : Set Plane) (P : A → Set Plane)
    (hX : ProblemStatement.SimplePolygon X)
    (hP : ∀ i, ProblemStatement.SimplePolygon (P i))
    (hcover : (⋃ i, P i) = X)
    (hdis : Pairwise (fun i j => Disjoint (interior (P i)) (interior (P j)))) :
    ∃ n : Option A → ℕ, ∃ v : ∀ i, Fin (n i) → Plane,
    ∃ s : ∀ i, Fin (n i) → Finset ℝ,
    ∃ D : Data n v s (CommonEdgeOwners.withExterior X P), ∃ c : ℝ,
    ∃ V : Finset Plane, ∃ hends : ∀ d, D.start d ∈ V ∧ D.finish d ∈ V,
      (∀ i, 3 ≤ n i) ∧
      (∀ i, Function.Injective (v i)) ∧
      (∀ i, frontier (CommonEdgeOwners.withExterior X P i) =
        ⋃ k, ProblemStatement.edge (v i) k) ∧
      (∀ i k l, k ≠ l → ∀ x ∈ ProblemStatement.edge (v i) k ∩ ProblemStatement.edge (v i) l,
        (x = v i k ∨ x = v i (ProblemStatement.next k)) ∧
        (x = v i l ∨ x = v i (ProblemStatement.next l))) ∧
      (∀ i k t, t ∈ s i k ↔ 0 ≤ t ∧ t ≤ 1 ∧
        edgePoint (v i k) (v i (ProblemStatement.next k)) t ∈ V) ∧
      (∀ i k, v i k ∈ V) ∧
      (∀ d, shearX c (D.start d) ≠ shearX c (D.finish d)) ∧
      Set.range D.start = (V : Set Plane) ∧
      (∀ a b, D.start a = D.start b → ∃ m : ℕ,
        ((D.rho : Occurrence n s → Occurrence n s)^[m]) a = b) ∧
      (∀ a b, Relation.ReflTransGen
        (fun p q : Plane => ∃ d, D.start d = p ∧ D.finish d = q)
        (D.start a) (D.start b)) ∧
      (∀ e f : Edge D c, f ≠ e →
        edgePoint (D.start e.val) (D.finish e.val) (1/2) ∉
          edgeSet (D.start f.val) (D.finish f.val)) ∧
      (∀ a b, Relation.ReflTransGen
        (ReducedIncidence.Adj (source D c V hends) (target D c V hends)) a b) := by
  classical
  obtain ⟨n,v,s,hn,hv,hb,hs,hex,D,hrange,hrot,hreach⟩ :=
    dissection_connected X P hX hP hcover hdis
  letI : Fintype (Occurrence n s) := Fintype.ofFinite _
  obtain ⟨c,hnv⟩ := exists_nonvertical D.start D.finish (fun d => D.nondegenerate d.1 d.2)
  let V : Finset Plane := Finset.univ.biUnion (fun i => Finset.univ.image (v i))
  have hends (d : Occurrence n s) : D.start d ∈ V ∧ D.finish d ∈ V :=
    ⟨(endpoint_membership D V hex d).1.2,(endpoint_membership D V hex d).2.2⟩
  have hvmem (i : Option A) (k : Fin (n i)) : v i k ∈ V := by
    apply Finset.mem_biUnion.mpr
    exact ⟨i,Finset.mem_univ _,Finset.mem_image.mpr ⟨k,Finset.mem_univ _,rfl⟩⟩
  obtain ⟨hc,_,_,_⟩ := CommonEdgeOwners.withExterior_data X P hX hP hcover hdis
  have htwo := original_at_most_two X P hX hP hcover hdis n v hn hv hb hs
  exact ⟨n,v,s,D,c,V,hends,hn,hv,hb,hs,hex,hvmem,hnv,hrange,hrot,hreach,
    midpoint_off_other D c V hn hv hb hs hex hvmem hc htwo,
    connected D c hnv V hends hrange hreach⟩

end
end PolygonDissection.CellEdgeGraph
end

section
-- Source: PolygonDissection/Research/RowGraph/SameGap.lean
-- import hoisted: import PolygonDissection.Research.RowGraph.SelfReturns

/-! # At equality a same-gap return consumes a unit of rank -/
namespace PolygonDissection.Research.RowGraph
open Equiv Equiv.Perm LeafPairTransport Finset
open scoped Classical BigOperators
noncomputable section


namespace Wiring
variable {I : Type*} (W : Wiring I) [Fintype I]

structure ReturnBounds : Prop where
  cost : W.sides true ≤ W.crossings + W.toll
  single : W.crossings = 1 → 0 < W.circuits
  twice : W.crossings = 2 → W.sides false = 2 + W.oddEnds false ∧ 2 ∣ W.sides false

end Wiring

namespace Wiring
variable {I : Type*} [Fintype I] (W : Wiring I)
local notation "R" => Cycles W.next
local notation "F" => W.cut.Class
variable {α : ℝ} (o : W.Ordered α)

local notation "M" => W.tally WalkData.marks
local notation "X" => W.crossings
local notation "C" => W.loops.card
local notation "L" => (W.sides false + W.sides true)
local notation "T" => W.toll
local notation "Y" => (W.oddEnds false + W.oddEnds true)
local notation "O" => W.oddCycles

variable {k : Bool} (ret : W.SelfReturns k)
include ret

theorem self_class {d} (fix : W.join d = d) (h : W.cut.cls d ∈ W.confined k) :
    W.cut.cls (W.across d) = W.cut.cls d := by
  let a : Leaf W.join := ⟨d,fix⟩
  let b : Leaf W.join := W.cut.other a
  have same : W.cut.cls b.val = W.cut.cls d := W.cut.cls_other a
  have color (x : Leaf W.join) (e : W.cut.cls x.val = W.cut.cls d) : W.kind x.val.1 = k := by
    by_contra n
    have p := (W.visit_iff _ _).mpr ⟨x.val,e,x.property,Bool.eq_not_of_ne n⟩
    exact (Nat.ne_of_gt p) ((W.in_confined _ _).mp h)
  have node : W.node b.val = W.node d := ret _ _ b.property fix (color b same) (color a rfl) same
  have bit : b.val.2 = !d.2 := by
    apply Bool.eq_not_of_ne
    intro e
    apply W.cut.other_ne a
    apply Subtype.ext
    exact (W.port_at b.val).symm.trans (by rw [node,e];exact W.port_at d)
  have e : b.val = W.across d := (W.port_at b.val).symm.trans (by rw [node,bit];rfl)
  exact e ▸ same

include o in
theorem self_bound (conn : W.Connected) (opp : W.Meets (!k)) :
    2 * (W.confined k).card + L ≤ M + 2 := by
  have missing : ∃ c, c ∉ W.confined k := by
    obtain ⟨c,v⟩ := opp
    exact ⟨c,mt (W.in_confined c k).mp (Nat.ne_of_gt v)⟩
  refine (W.single_pin o conn opp _ missing ?_).1
  intro i g h
  have t (b : Bool) : W.join (W.port i b) = W.port i b := (W.join_eq _).mpr (by rwa [Track.at_port])
  rcases h with h|h
  · have e := W.self_class ret (t true) h
    rw [Track.across_port] at e
    exact e.symm
  have e := W.self_class ret (t false) h
  rw [Track.across_port] at e
  exact e

omit ret
include o

theorem direct_return (irr : Irrational α) (conn : W.Connected) (both : W.Both)
    (eq : W.OneSided) (r : W.SelfReturns true) : W.ReturnBounds := by
  obtain ⟨min,str⟩ := W.minimum_cost o conn irr both.1
  have cap := W.closed_price
  have lim := W.returns_le o false
  have mod := W.marks_mod o
  have toll := W.toll_pos both
  unfold OneSided at eq
  have sat : 2 * C + L + 2*T = M + 2 := by omega
  have cost : W.sides true ≤ X + T := by
    have bound := W.self_bound o r conn both.1
    have := (W.counted o true).2
    omega
  refine ⟨cost,?_,?_⟩
  · intro one
    have t : T = 0 := if_neg fun h => by have := h.2;omega
    have unit := str sat (by omega)
    have z : 0 < O := by
      by_contra! no
      have := unit (by omega) true both.2
      omega
    unfold circuits
    omega
  intro two
  have t : T = 0 := if_neg fun h => by have := h.2;omega
  exact ⟨by omega,(W.loops_bound o conn both.1).2 (by omega) (by omega) irr false⟩

omit o
theorem return_bounds (o : W.Ordered α) (irr : Irrational α)
    (ret : W.SelfReturns true) {b} (both : (W.part b).Both) (eq : (W.part b).OneSided) :
    (W.part b).ReturnBounds :=
  (W.part b).direct_return (W.ordered_part b o) irr (W.connected_part b) both eq (ret.restrict b)

end Wiring

end
end PolygonDissection.Research.RowGraph
end

section
-- Source: PolygonDissection/CellParityTrace.lean
-- import hoisted: import PolygonDissection.CellEdgeGraph
-- import hoisted: import PolygonDissection.BoundaryParityTrace
-- import hoisted: import Mathlib.Topology.LocallyConstant.Basic
-- import hoisted: import Mathlib.Algebra.Field.ZMod

open Set
namespace PolygonDissection.CellParityTrace
open AffineSectorTransport GeometricSubdivision LocalPolygonGeometry
open CellOwnerWitness DirectedCells CellIncidence CellEdgeGraph RayParityPlane
noncomputable section

variable {I : Type*} [Finite I] {n : I → ℕ} {v : ∀ i, Fin (n i) → Plane}
  {s : ∀ i, Fin (n i) → Finset ℝ} {Q : I → Set Plane}

local instance : DecidableEq I := Classical.decEq I

local instance (D : Data n v s Q) (c : ℝ) : Fintype (Edge D c) := Fintype.ofFinite _

variable (D : Data n v s Q) (c : ℝ) (V : Finset Plane)
  (hends : ∀ d, D.start d ∈ V ∧ D.finish d ∈ V)

def rayValue (w : Edge D c → ZMod 2) : Plane → ZMod 2 :=
  planeValue c (fun p : ↥V => p.val) (source D c V hends) (target D c V hends) w

theorem interior_off_cells
    (hb : ∀ i, frontier (Q i) = ⋃ k, ProblemStatement.edge (v i) k)
    (hex : ∀ i k t, t ∈ s i k ↔ 0 ≤ t ∧ t ≤ 1 ∧
      edgePoint (v i k) (v i (ProblemStatement.next k)) t ∈ V)
    (hc : ∀ i, IsClosed (Q i))
    (hreg : ∀ i, closure (interior (Q i)) = Q i)
    (hdis : Pairwise (fun i j => Disjoint (interior (Q i)) (interior (Q j))))
    (i : I) (p : Plane) (hp : p ∈ interior (Q i)) (d : Occurrence n s) :
    p ∉ edgeSet (D.start d) (D.finish d) := by
  rw [← occurrence_support]
  intro hd
  have hf := cell_boundary V hb hex d hd
  by_cases he : i = d.1
  · rw [← he,(hc i).frontier_eq] at hf
    exact hf.2 hp
  · have hj : p ∈ Q d.1 := by rw [(hc d.1).frontier_eq] at hf; exact hf.1
    have h := overlap_boundary hc hreg hdis he (interior_subset hp) hj
    rw [(hc i).frontier_eq] at h
    exact h.2 hp

theorem interior_value_eq
    (hb : ∀ i, frontier (Q i) = ⋃ k, ProblemStatement.edge (v i) k)
    (hex : ∀ i k t, t ∈ s i k ↔ 0 ≤ t ∧ t ≤ 1 ∧
      edgePoint (v i k) (v i (ProblemStatement.next k)) t ∈ V)
    (hc : ∀ i, IsClosed (Q i))
    (hreg : ∀ i, closure (interior (Q i)) = Q i)
    (hdis : Pairwise (fun i j => Disjoint (interior (Q i)) (interior (Q j))))
    (w : Edge D c → ZMod 2)
    (heven : ∀ a, RayParityAlgebra.incidence (source D c V hends) (target D c V hends) w a = 0)
    (i : I) (S : Set Plane) (hS : S ⊆ interior (Q i)) (hpre : IsPreconnected S)
    (x : Plane) (hx : x ∈ S) (y : Plane) (hy : y ∈ S) :
    rayValue D c V hends w x = rayValue D c V hends w y := by
  classical
  letI : PreconnectedSpace S := isPreconnected_iff_preconnectedSpace.mp hpre
  have hf : IsLocallyConstant (fun z : S => rayValue D c V hends w z.val) := by
    apply (IsLocallyConstant.iff_exists_open _).mpr
    intro z
    obtain ⟨U,hU,hzU,heq⟩ := plane_value_locally_constant c (fun a : ↥V => a.val)
      (source D c V hends) (target D c V hends) w (fun e => e.property) heven z.val
      (fun e => interior_off_cells D V hb hex hc hreg hdis i z.val (hS z.property) e.val)
    exact ⟨Subtype.val ⁻¹' U,hU.preimage continuous_subtype_val,hzU,
      fun a ha => heq a.val ha⟩
  exact hf.apply_eq_of_preconnectedSpace ⟨x,hx⟩ ⟨y,hy⟩

/-- Every face, including the exterior, gets one boundary trace value.
The inputs are exactly the raw simple-boundary and regular-closed facts
already derived from the original dissection. Interior connectedness is
not assumed or needed. -/
theorem boundary_traces
    (hb : ∀ i, frontier (Q i) = ⋃ k, ProblemStatement.edge (v i) k)
    (hex : ∀ i k t, t ∈ s i k ↔ 0 ≤ t ∧ t ≤ 1 ∧
      edgePoint (v i k) (v i (ProblemStatement.next k)) t ∈ V)
    (hbound : ∀ i, ProblemStatement.SimpleBoundary (Q i))
    (hc : ∀ i, IsClosed (Q i))
    (hreg : ∀ i, closure (interior (Q i)) = Q i)
    (hdis : Pairwise (fun i j => Disjoint (interior (Q i)) (interior (Q j))))
    (w : Edge D c → ZMod 2)
    (heven : ∀ a, RayParityAlgebra.incidence (source D c V hends) (target D c V hends) w a = 0) :
    ∃ l : I → ZMod 2, ∀ i p, p ∈ frontier (Q i) → ∃ U : Set Plane,
      IsOpen U ∧ p ∈ U ∧ ∀ z ∈ U ∩ interior (Q i), rayValue D c V hends w z = l i := by
  have hne (i : I) : (frontier (Q i)).Nonempty := by
    obtain ⟨k,hk,u,_,hu,_⟩ := hbound i
    have hk0 : 0 < k := by omega
    let a : Fin k := ⟨0,hk0⟩
    refine ⟨u a,?_⟩
    rw [hu]
    exact mem_iUnion.mpr ⟨a,by
      rw [ProblemStatement.edge,← SimplePolygonLocal.edgeSet_eq_segment]
      exact ⟨0,⟨le_refl _,zero_le_one⟩,by simp [edgePoint]⟩⟩
  have one (i : I) := BoundaryParityTrace.constant_boundary_trace (Q i)
    (rayValue D c V hends w) (hc i) (hreg i)
    (SimplePolygonLocal.simple_boundary_preconnected _ (hbound i)) (hne i)
    (fun p hp => by
      obtain ⟨U,A,B,hU,hpU,hA,hB,hs,_,_⟩ :=
        SimplePolygonLocal.simple_boundary_local_sides _ (hbound i) p hp
      exact ⟨U,A,B,hU,hpU,hA,hB,hs⟩)
    (interior_value_eq D c V hends hb hex hc hreg hdis w heven i)
  choose l hl using one
  exact ⟨l,hl⟩

theorem signedLine_transverse_midpoint (a b : Plane) (c t : ℝ) :
    CellOrientation.signedLine a b (transverse c (edgePoint a b (1/2)) t) =
      (shearX c b - shearX c a)*t := by
  simp only [CellOrientation.signedLine,transverse,edgePoint,shearX,det]
  ring

/-- The checked interior germs identify the two transverse samples with
the two actual owners, so the geometric ray jump is their trace difference. -/
theorem trace_difference
    (hb : ∀ i, frontier (Q i) = ⋃ k, ProblemStatement.edge (v i) k)
    (hex : ∀ i k t, t ∈ s i k ↔ 0 ≤ t ∧ t ≤ 1 ∧
      edgePoint (v i k) (v i (ProblemStatement.next k)) t ∈ V)
    (w : Edge D c → ZMod 2) (l : I → ZMod 2)
    (htrace : ∀ i p, p ∈ frontier (Q i) → ∃ U : Set Plane,
      IsOpen U ∧ p ∈ U ∧ ∀ z ∈ U ∩ interior (Q i), rayValue D c V hends w z = l i)
    (hoff : ∀ e f : Edge D c, f ≠ e →
      edgePoint (D.start e.val) (D.finish e.val) (1/2) ∉
        edgeSet (D.start f.val) (D.finish f.val)) (e : Edge D c) :
    w e = l (D.twin e.val).1 - l e.val.1 := by
  classical
  let p := edgePoint (D.start e.val) (D.finish e.val) (1/2)
  have hp : p ∈ occurrenceSet v s e.val := by
    rw [occurrence_support]
    exact ⟨1/2,⟨by norm_num,by norm_num⟩,rfl⟩
  have hpt : p ∈ occurrenceSet v s (D.twin e.val) := (D.twin_cell e.val).symm ▸ hp
  obtain ⟨U,hU,hpU,hu⟩ := htrace e.val.1 p (cell_boundary V hb hex e.val hp)
  obtain ⟨T,hT,hpT,ht⟩ := htrace (D.twin e.val).1 p
    (cell_boundary V hb hex (D.twin e.val) hpt)
  have hg := D.left_germ e.val.1 e.val.2
  change CellOrientation.SideAt (Q e.val.1) (D.start e.val) (D.finish e.val) p true at hg
  obtain ⟨G,hG,hpG,hg⟩ := hg
  have hgt := D.left_germ (D.twin e.val).1 (D.twin e.val).2
  have hmid : edgePoint (D.start (D.twin e.val)) (D.finish (D.twin e.val)) (1/2) = p := by
    rw [twin_start,twin_finish]
    ext <;> simp only [p,edgePoint] <;> ring
  change CellOrientation.SideAt (Q (D.twin e.val).1)
    (D.start (D.twin e.val)) (D.finish (D.twin e.val))
    (edgePoint (D.start (D.twin e.val)) (D.finish (D.twin e.val)) (1/2)) true at hgt
  rw [hmid] at hgt
  obtain ⟨H,hH,hpH,hgt⟩ := hgt
  let N := (U ∩ T) ∩ (G ∩ H)
  obtain ⟨t,ht0,hminus,hplus,hcross⟩ := midpoint_cross c (fun a : ↥V => a.val)
    (source D c V hends) (target D c V hends) w (fun f => f.property) e p rfl
    (hoff e) N ((hU.inter hT).inter (hG.inter hH)) ⟨⟨hpU,hpT⟩,hpG,hpH⟩
  have hplusI : transverse c p t ∈ interior (Q e.val.1) := by
    apply (hg _ hplus.2.1).mpr
    change 0 < CellOrientation.signedLine _ _ _
    rw [signedLine_transverse_midpoint]
    exact mul_pos (sub_pos.mpr e.property) ht0
  have hminusI : transverse c p (-t) ∈ interior (Q (D.twin e.val).1) := by
    apply (hgt _ hminus.2.2).mpr
    change 0 < CellOrientation.signedLine _ _ _
    rw [twin_start,twin_finish,CellOrientation.signedLine_reverse,
      signedLine_transverse_midpoint]
    nlinarith [mul_pos (sub_pos.mpr e.property) ht0]
  have hm := ht _ ⟨hminus.1.2,hminusI⟩
  have hp' := hu _ ⟨hplus.1.1,hplusI⟩
  change rayValue D c V hends w (transverse c p (-t)) -
    rayValue D c V hends w (transverse c p t) = w e at hcross
  rw [hm,hp'] at hcross
  exact hcross.symm

/-- Every even weight on the actual cells is a difference of face labels.
This is the geometric surjectivity direction of the cycle-space theorem. -/
theorem kernel_in_potential_range
    (hb : ∀ i, frontier (Q i) = ⋃ k, ProblemStatement.edge (v i) k)
    (hex : ∀ i k t, t ∈ s i k ↔ 0 ≤ t ∧ t ≤ 1 ∧
      edgePoint (v i k) (v i (ProblemStatement.next k)) t ∈ V)
    (hbound : ∀ i, ProblemStatement.SimpleBoundary (Q i))
    (hc : ∀ i, IsClosed (Q i))
    (hreg : ∀ i, closure (interior (Q i)) = Q i)
    (hdis : Pairwise (fun i j => Disjoint (interior (Q i)) (interior (Q j))))
    (hoff : ∀ e f : Edge D c, f ≠ e →
      edgePoint (D.start e.val) (D.finish e.val) (1/2) ∉
        edgeSet (D.start f.val) (D.finish f.val)) (r : ↥V) (i₀ : I) :
    LinearMap.ker (ReducedIncidence.boundary (K := ZMod 2) r
      (source D c V hends) (target D c V hends)) ≤
    LinearMap.range (ReducedIncidence.potential (K := ZMod 2) i₀
      (fun e : Edge D c => e.val.1) (fun e => (D.twin e.val).1)) := by
  classical
  intro w hw
  have heven : ∀ a, RayParityAlgebra.incidence (source D c V hends)
      (target D c V hends) w a = 0 := by
    have hother (a : ↥V) (ha : a ≠ r) : RayParityAlgebra.incidence
        (source D c V hends) (target D c V hends) w a = 0 := by
      have h := congrFun (LinearMap.mem_ker.mp hw) ⟨a,ha⟩
      simpa only [ReducedIncidence.boundary_apply,RayParityAlgebra.incidence,Pi.zero_apply] using h
    intro a
    by_cases ha : a = r
    · subst a
      exact RayParityAlgebra.incidence_root_zero _ _ w r hother
    · exact hother a ha
  obtain ⟨l,hl⟩ := boundary_traces D c V hends hb hex hbound hc hreg hdis w heven
  let x : {i : I // i ≠ i₀} → ZMod 2 := fun i => l i.val - l i₀
  have hext (i : I) : ReducedIncidence.extendZero i₀ x i = l i - l i₀ := by
    by_cases h : i = i₀
    · subst i
      simp [ReducedIncidence.extendZero]
    · simp [ReducedIncidence.extendZero,h,x]
  refine ⟨x,?_⟩
  funext e
  change ReducedIncidence.extendZero i₀ x (D.twin e.val).1 -
    ReducedIncidence.extendZero i₀ x e.val.1 = w e
  rw [hext,hext,trace_difference D c V hends hb hex w l hl hoff e]
  ring

end
end PolygonDissection.CellParityTrace
end

section
-- Source: PolygonDissection/Research/RowGraph/DoubleCross.lean
-- import hoisted: import PolygonDissection.Research.RowGraph.SameGap

/-! # Concentration of the crossing paths in a single block -/
namespace PolygonDissection.Research.RowGraph
open Equiv Equiv.Perm LeafPairTransport Finset
open scoped Classical BigOperators
noncomputable section

namespace Wiring
variable {I : Type*} [Fintype I] (W : Wiring I)

/-- If a fibre uses every crossing, its first-rim visits dominate
the crossing count. Equality identifies membership at every such
visit. This applies to row blocks and vertex components alike. -/
theorem crossing_fibre {Z : Type*} (f : W.cut.Class → Z) (z : Z)
    (all : fibre f (fun i => (W.record i).crosses) z = W.tally WalkData.crosses) :
    W.tally WalkData.crosses ≤ fibre f (fun i => (W.record i).visits false) z ∧
    (W.tally WalkData.crosses = fibre f (fun i => (W.record i).visits false) z →
      ∀ i, 0 < (W.record i).visits false → (f i = z ↔ (W.record i).Mixed)) := by
  have cr (i) (_ : i ∈ univ) : (if f i = z then (W.record i).crosses else 0) ≤
      (W.record i).crosses := by split <;> omega
  have le (i) (_ : i ∈ univ) : (if f i = z then (W.record i).crosses else 0) ≤
      (if f i = z then (W.record i).visits false else 0) := by
    unfold WalkData.crosses WalkData.Mixed
    split_ifs <;> omega
  unfold fibre at *
  rw [sum_filter] at all
  rw [sum_filter,← all]
  refine ⟨sum_le_sum le,fun e i v => ?_⟩
  have k := (sum_eq_sum_iff_of_le le).mp e _ (mem_univ i)
  have q := (sum_eq_sum_iff_of_le cr).mp all _ (mem_univ i)
  rw [q] at k
  unfold WalkData.crosses at k
  split_ifs at k <;> first | tauto | omega

theorem district_sum (B : W.Block) (v) :
    fibre W.district (fun i => v (W.record i)) B = (W.part B).tally v := by
  symm
  apply sum_bij (fun i _ => W.pieceClass B i)
  · intro i _
    simp only [mem_filter,mem_univ,W.district_piece,and_self]
  · exact fun _ _ _ _ e => W.class_inj _ e
  · intro y m
    obtain ⟨⟨i,j⟩,rfl⟩ := W.partition.surjective y
    simp only [mem_filter,mem_univ,true_and] at m
    have e := (W.district_piece i j).symm.trans m
    subst i
    exact ⟨_,mem_univ j,rfl⟩
  exact fun i _ => congrArg v (W.record_piece _ _).symm

variable (bounds : ∀ j, (W.part j).Bounds)
include bounds

variable {α : ℝ} (o : W.Ordered α) (irr : Irrational α)
    (ret : W.SelfReturns true) (paid : ∀ j ∈ W.leftBlocks, (W.part j).OneSided)
include o irr ret paid

theorem left_returns {j} (m : j ∈ W.leftBlocks) : (W.part j).ReturnBounds := by
  by_cases h : (W.part j).Meets true
  · exact W.return_bounds o irr ret ⟨W.in_left.mp m,h⟩ (paid j m)
  have n := (W.part j).pure_count (fun t => h t.2)
  exact ⟨(Nat.eq_zero_of_not_pos (mt ((bounds j).rim true).mpr h)).trans_le (Nat.zero_le _),
    fun e => by omega,fun e => by omega⟩

theorem return_cost :
    ∑ j ∈ W.leftBlocks, (W.part j).sides true ≤ W.crossings + W.taxes := by
  rw [← W.sum_mix bounds]
  exact (sum_le_sum (fun _ m => (W.left_returns bounds o irr ret paid m).cost)).trans
    (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => Nat.zero_le _))

/-- Two crossings cannot be split between blocks if only one
odd closed circuit is affordable. With at most one odd return,
the two crossings then occupy exactly two first-rim sides. -/
theorem double_cross (x : W.crossings = 2) (c : W.leftReserve ≤ 1)
    (odd : W.oddEnds false ≤ 1) :
    ∃ B, ∀ d, 0 < (W.record d).visits false → (W.district d = B ↔ (W.record d).Mixed) := by
  have eq := (W.sum_crossings bounds).trans x
  have le (j) : (W.part j).crossings ≤ 2 := (single_le_sum (f := fun j => (W.part j).crossings)
    (fun _ _ => Nat.zero_le _) (mem_univ j)).trans_eq eq
  obtain ⟨B,m,two⟩ : ∃ j ∈ W.leftBlocks, (W.part j).crossings = 2 := by
    by_contra! n
    have side (j) (_ : j ∈ univ) : (W.part j).crossings ≤
        if j ∈ W.leftBlocks then (W.part j).circuits else 0 := by
      split
      · next m =>
        have unit := (W.left_returns bounds o irr ret paid m).single
        have := n j m
        specialize le j
        omega
      · next m =>
        exact ((W.part j).pure_count (fun t => m (W.in_left.mpr t.1))).1.le
    have q := sum_le_sum side
    rw [eq,← sum_filter,filter_mem_eq_inter,univ_inter] at q
    exact Nat.not_succ_le_self _ (q.trans c)
  obtain ⟨s,ev⟩ := (W.left_returns bounds o irr ret paid m).twice two
  have y := (single_le_sum (f := fun j => (W.part j).oddEnds false)
    (fun _ _ => Nat.zero_le _) (mem_univ B)).trans ((W.sum_odd_ends false).trans_le odd)
  have f : (W.part B).sides false = 2 := by omega
  have total := W.twice_cross bounds
  refine ⟨B,(W.crossing_fibre W.district B ?_).2 ?_⟩
  · rw [W.district_sum,(bounds B).cross,total,x,two]
  · rw [W.district_sum B (fun d => d.visits false),(bounds B).ends,total,x,f]

end Wiring

end
end PolygonDissection.Research.RowGraph
end

section
-- Source: PolygonDissection/CellCycleSpace.lean
-- Modified for Lean 4.32.2 by the RegularJordan port; upstream 757b4a18, Apache-2.0.
-- import hoisted: import PolygonDissection.CellParityTrace

open Set
open scoped BigOperators
namespace PolygonDissection.CellCycleSpace
open AffineSectorTransport GeometricSubdivision LocalPolygonGeometry
open CellOwnerWitness DirectedCells CellIncidence CellEdgeGraph RayParityPlane CellParityTrace
noncomputable section

variable {I : Type*} [Fintype I] {n : I → ℕ} {v : ∀ i, Fin (n i) → Plane}
  {s : ∀ i, Fin (n i) → Finset ℝ} {Q : I → Set Plane}

local instance : DecidableEq I := Classical.decEq I
local instance : Fintype (Occurrence n s) := Fintype.ofFinite _
local instance (D : Data n v s Q) (c : ℝ) : Fintype (Edge D c) := Fintype.ofFinite _

variable (D : Data n v s Q) (c : ℝ)
  (hnv : ∀ d, shearX c (D.start d) ≠ shearX c (D.finish d))

include hnv in
theorem sum_darts {K : Type*} [AddCommMonoid K] (f : Occurrence n s → K) :
    (∑ d, f d) = ∑ e : Edge D c, (f e.val + f (D.twin e.val)) := by
  rw [← (dartEquiv D c hnv).sum_comp f,Fintype.sum_prod_type]
  simp only [Fintype.sum_bool,dartEquiv,Equiv.coe_fn_mk,
    if_true,Bool.false_eq_true,if_false]
  apply Finset.sum_congr rfl
  intro e _
  exact add_comm _ _

def faceWeight (l : I → ZMod 2) (e : Edge D c) : ZMod 2 :=
  l (D.twin e.val).1 - l e.val.1

include hnv in
theorem faceWeight_rep (l : I → ZMod 2) (d : Occurrence n s) :
    faceWeight D c l (rep D c hnv d) = l (D.twin d).1 - l d.1 := by
  classical
  by_cases h : shearX c (D.start d) < shearX c (D.finish d)
  · simp [faceWeight,rep,h]
  · simp [faceWeight,rep,h,D.twin_involutive d,sub_eq_add_neg,
      ZMod.neg_eq_self_mod_two,add_comm]

include hnv in
/-- The reduced graph incidence is exactly the sum over outgoing darts.
The positive representative is the same one used for the ray coordinate. -/
theorem incidence_dart_sum (w : Edge D c → ZMod 2) (p : Plane) :
    (∑ e : Edge D c, w e * ((if D.finish e.val = p then 1 else 0) -
      (if D.start e.val = p then 1 else 0))) =
    ∑ d : Occurrence n s, if D.start d = p then w (rep D c hnv d) else 0 := by
  classical
  rw [sum_darts D c hnv]
  apply Finset.sum_congr rfl
  intro e _
  rw [rep_positive,rep_twin,rep_positive,twin_start]
  split_ifs <;> simp [sub_eq_add_neg,ZMod.neg_eq_self_mod_two,ZModModule.add_self]

include hnv in
theorem face_incidence_zero (l : I → ZMod 2) (p : Plane) :
    (∑ e : Edge D c, faceWeight D c l e * ((if D.finish e.val = p then 1 else 0) -
      (if D.start e.val = p then 1 else 0))) = 0 := by
  classical
  rw [incidence_dart_sum D c hnv]
  simp_rw [faceWeight_rep D c hnv]
  have hrho : (∑ d : Occurrence n s, if D.start d = p then l (D.twin d).1 else 0) =
      ∑ d : Occurrence n s, if D.start d = p then l d.1 else 0 := by
    have h := Equiv.sum_comp D.rho (fun d => if D.start d = p then l d.1 else 0)
    change (∑ d : Occurrence n s, if D.start (D.rho d) = p then l (D.twin d).1 else 0) = _ at h
    simpa only [D.rho_start] using h
  have hsplit : (∑ d : Occurrence n s, if D.start d = p then l (D.twin d).1 - l d.1 else 0) =
      (∑ d : Occurrence n s, if D.start d = p then l (D.twin d).1 else 0) -
      ∑ d : Occurrence n s, if D.start d = p then l d.1 else 0 := by
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro d _
    split_ifs <;> simp
  rw [hsplit,hrho,sub_self]

variable (V : Finset Plane)
  (hends : ∀ d, D.start d ∈ V ∧ D.finish d ∈ V)

include hnv in
theorem potential_in_kernel (r : ↥V) (i₀ : I) :
    LinearMap.range (ReducedIncidence.potential (K := ZMod 2) i₀
      (fun e : Edge D c => e.val.1) (fun e => (D.twin e.val).1)) ≤
    LinearMap.ker (ReducedIncidence.boundary (K := ZMod 2) r
      (source D c V hends) (target D c V hends)) := by
  classical
  rintro w ⟨x,rfl⟩
  apply LinearMap.mem_ker.mpr
  funext a
  rw [ReducedIncidence.boundary_apply]
  have h := face_incidence_zero D c hnv (ReducedIncidence.extendZero i₀ x) a.val.val
  simpa [faceWeight,source,target,Subtype.ext_iff,ReducedIncidence.potential] using h

include hnv in
theorem potential_range_eq_kernel
    (hb : ∀ i, frontier (Q i) = ⋃ k, ProblemStatement.edge (v i) k)
    (hex : ∀ i k t, t ∈ s i k ↔ 0 ≤ t ∧ t ≤ 1 ∧
      edgePoint (v i k) (v i (ProblemStatement.next k)) t ∈ V)
    (hbound : ∀ i, ProblemStatement.SimpleBoundary (Q i))
    (hc : ∀ i, IsClosed (Q i))
    (hreg : ∀ i, closure (interior (Q i)) = Q i)
    (hdis : Pairwise (fun i j => Disjoint (interior (Q i)) (interior (Q j))))
    (hoff : ∀ e f : Edge D c, f ≠ e →
      edgePoint (D.start e.val) (D.finish e.val) (1/2) ∉
        edgeSet (D.start f.val) (D.finish f.val)) (r : ↥V) (i₀ : I) :
    LinearMap.range (ReducedIncidence.potential (K := ZMod 2) i₀
      (fun e : Edge D c => e.val.1) (fun e => (D.twin e.val).1)) =
    LinearMap.ker (ReducedIncidence.boundary (K := ZMod 2) r
      (source D c V hends) (target D c V hends)) :=
  le_antisymm (potential_in_kernel D c hnv V hends r i₀)
    (kernel_in_potential_range D c V hends hb hex hbound hc hreg hdis hoff r i₀)

include hnv in
/-- One rotation orbit at each vertex and primal reachability propagate
edgewise face-label equality. No second graph or reachability construction
on faces is required. -/
theorem face_labels_constant {L : Type*} (l : I → L)
    (hn : ∀ i, 3 ≤ n i)
    (hb : ∀ i, frontier (Q i) = ⋃ k, ProblemStatement.edge (v i) k)
    (hex : ∀ i k t, t ∈ s i k ↔ 0 ≤ t ∧ t ≤ 1 ∧
      edgePoint (v i k) (v i (ProblemStatement.next k)) t ∈ V)
    (hvmem : ∀ i k, v i k ∈ V)
    (hrot : ∀ a b, D.start a = D.start b → ∃ m : ℕ,
      ((D.rho : Occurrence n s → Occurrence n s)^[m]) a = b)
    (hreach : ∀ a b, Relation.ReflTransGen
      (fun p q : Plane => ∃ d, D.start d = p ∧ D.finish d = q)
      (D.start a) (D.start b))
    (hedge : ∀ e : Edge D c, l e.val.1 = l (D.twin e.val).1) (i₀ i : I) : l i = l i₀ := by
  classical
  have htwin (d : Occurrence n s) : l d.1 = l (D.twin d).1 := by
    have h := hedge (rep D c hnv d)
    by_cases hp : shearX c (D.start d) < shearX c (D.finish d)
    · simpa only [rep,dif_pos hp] using h
    · simpa only [rep,dif_neg hp,D.twin_involutive d] using h.symm
  have hsame (a b : Occurrence n s) (he : D.start a = D.start b) : l a.1 = l b.1 := by
    have hstep (d : Occurrence n s) : l (D.rho d).1 = l d.1 := (htwin d).symm
    have hiter (m : ℕ) : l (((D.rho : Occurrence n s → Occurrence n s)^[m]) a).1 = l a.1 := by
      induction m with
      | zero => rfl
      | succ m ih => rw [Function.iterate_succ_apply',hstep]; exact ih
    obtain ⟨m,hm⟩ := hrot a b he
    exact (hm ▸ hiter m).symm
  have hall (a b : Occurrence n s) : l b.1 = l a.1 := by
    have lift (p q : Plane) (h : Relation.ReflTransGen
        (fun p q : Plane => ∃ d, D.start d = p ∧ D.finish d = q) p q)
        (initial : ∀ d, D.start d = p → l d.1 = l a.1) :
        ∀ d, D.start d = q → l d.1 = l a.1 := by
      induction h with
      | refl => exact initial
      | @tail q z _ hstep ih =>
        obtain ⟨d,hd,hf⟩ := hstep
        intro e he
        have hp : D.start e = D.start (D.phi d) :=
          he.trans (hf.symm.trans (D.phi_endpoint d).symm)
        exact (hsame e (D.phi d) hp).trans (ih d hd)
    exact lift _ _ (hreach a b) (fun d hd => hsame d a hd) b rfl
  obtain ⟨a⟩ := face_nonempty D V hn hb hex hvmem i₀
  obtain ⟨b⟩ := face_nonempty D V hn hb hex hvmem i
  exact hall ⟨i₀,a⟩ ⟨i,b⟩

end
end PolygonDissection.CellCycleSpace
end

section
-- Source: PolygonDissection/CellKernelCount.lean
-- import hoisted: import PolygonDissection.CellCycleSpace

/-! Recovery draft after the previous Work session stopped.
All results in this file require a new Lean build and dependency audit.
The checked CellCycleSpace and its dependencies are unchanged. -/

open Set
open scoped BigOperators
namespace PolygonDissection.CellKernelCount
open AffineSectorTransport GeometricSubdivision LocalPolygonGeometry
open CellOwnerWitness DirectedCells CellIncidence CellEdgeGraph RayParityPlane CellCycleSpace
noncomputable section

variable {I : Type*} [Fintype I] {n : I → ℕ} {v : ∀ i, Fin (n i) → Plane}
  {s : ∀ i, Fin (n i) → Finset ℝ} {Q : I → Set Plane}

local instance : DecidableEq I := Classical.decEq I
local instance : Fintype (Occurrence n s) := Fintype.ofFinite _
local instance (D : Data n v s Q) (c : ℝ) : Fintype (Edge D c) := Fintype.ofFinite _

variable (D : Data n v s Q) (c : ℝ)
  (hnv : ∀ d, shearX c (D.start d) ≠ shearX c (D.finish d))
  (V : Finset Plane) (hends : ∀ d, D.start d ∈ V ∧ D.finish d ∈ V)

include hnv in
/-- Euler on the exact same finite graph and face witness. -/
theorem euler
    (hn : ∀ i, 3 ≤ n i)
    (hb : ∀ i, frontier (Q i) = ⋃ k, ProblemStatement.edge (v i) k)
    (hex : ∀ i k t, t ∈ s i k ↔ 0 ≤ t ∧ t ≤ 1 ∧
      edgePoint (v i k) (v i (ProblemStatement.next k)) t ∈ V)
    (hvmem : ∀ i k, v i k ∈ V)
    (hbound : ∀ i, ProblemStatement.SimpleBoundary (Q i))
    (hc : ∀ i, IsClosed (Q i))
    (hreg : ∀ i, closure (interior (Q i)) = Q i)
    (hdis : Pairwise (fun i j => Disjoint (interior (Q i)) (interior (Q j))))
    (hrot : ∀ a b, D.start a = D.start b → ∃ m : ℕ,
      ((D.rho : Occurrence n s → Occurrence n s)^[m]) a = b)
    (hreach : ∀ a b, Relation.ReflTransGen
      (fun p q : Plane => ∃ d, D.start d = p ∧ D.finish d = q)
      (D.start a) (D.start b))
    (hoff : ∀ e f : Edge D c, f ≠ e →
      edgePoint (D.start e.val) (D.finish e.val) (1/2) ∉
        edgeSet (D.start f.val) (D.finish f.val))
    (hconn : ∀ a b, Relation.ReflTransGen
      (ReducedIncidence.Adj (source D c V hends) (target D c V hends)) a b)
    (r : ↥V) (i₀ : I) :
    Fintype.card I + Fintype.card ↥V = Fintype.card (Edge D c) + 2 := by
  classical
  have hi := ReducedIncidence.potential_injective_of_constant (K := ZMod 2) i₀
    (fun e : Edge D c => e.val.1) (fun e => (D.twin e.val).1)
    (fun l he i => face_labels_constant D c hnv V l hn hb hex hvmem hrot hreach he i₀ i)
  have hk := potential_range_eq_kernel D c hnv V hends hb hex hbound hc hreg hdis hoff r i₀
  have h := ReducedIncidence.face_count_identity (K := ZMod 2) r
    (source D c V hends) (target D c V hends) (hconn r) _ hi hk
  have hf := ReducedIncidence.root_card i₀
  omega

/-- Outgoing dart count; the twin bijection makes it the usual degree. -/
def degree (p : Plane) : ℕ := by
  classical
  exact ∑ d : Occurrence n s, if D.start d = p then 1 else 0

include hends in
theorem degree_sum :
    (∑ p : ↥V, degree D p.val) = Fintype.card (Occurrence n s) := by
  classical
  unfold degree
  rw [Finset.sum_comm]
  have hsingle (d : Occurrence n s) :
      (∑ p : ↥V, if D.start d = p.val then (1 : ℕ) else 0) = 1 := by
    let p₀ : ↥V := ⟨D.start d,(hends d).1⟩
    rw [Finset.sum_eq_single p₀]
    · simp [p₀]
    · intro b _ hb
      have hne : D.start d ≠ b.val := fun h => hb (Subtype.ext h.symm)
      simp [hne]
    · simp
  simp_rw [hsingle]
  simp

theorem degree_ge_two (p : Plane) (d : Occurrence n s) (hd : D.start d = p) :
    2 ≤ degree D p := by
  classical
  have hrot : D.start (D.rho d) = p := (D.rho_start d).trans hd
  have hn := D.rho_ne d
  have h (e : Occurrence n s) :
      (if e = d then (1 : ℕ) else 0) + (if e = D.rho d then 1 else 0) ≤
        (if D.start e = p then 1 else 0) := by
    by_cases he : e = d
    · subst e
      simp [hd,Ne.symm hn]
    · by_cases hf : e = D.rho d
      · subst e
        simp [hn,hrot]
      · simp [he,hf]
  have hs := Finset.sum_le_sum (s := Finset.univ) (fun e _ => h e)
  rw [Finset.sum_add_distrib,Fintype.sum_ite_eq' d (fun _ => (1 : ℕ)),
    Fintype.sum_ite_eq' (D.rho d) (fun _ => (1 : ℕ))] at hs
  exact hs

include hnv hends in
theorem degree_surplus
    (hrange : Set.range D.start = (V : Set Plane))
    (heuler : Fintype.card I + Fintype.card ↥V = Fintype.card (Edge D c) + 2) :
    (∑ p : ↥V, (degree D p.val - 2)) + 4 = 2 * Fintype.card I := by
  classical
  have hd (p : ↥V) : 2 ≤ degree D p.val := by
    have hp : p.val ∈ Set.range D.start := by rw [hrange]; exact p.property
    obtain ⟨d,hd⟩ := hp
    exact degree_ge_two D p.val d hd
  have hsum := degree_sum D V hends
  have hcard := Fintype.card_congr (dartEquiv D c hnv)
  rw [Fintype.card_prod,Fintype.card_bool] at hcard
  have hsplit : (∑ p : ↥V, ((degree D p.val - 2) + 2)) =
      ∑ p : ↥V, degree D p.val := by
    apply Finset.sum_congr rfl
    intro p _
    exact Nat.sub_add_cancel (hd p)
  have htwo : (∑ _p : ↥V, (2 : ℕ)) = 2 * Fintype.card ↥V := by
    simp [Nat.mul_comm]
  rw [Finset.sum_add_distrib,htwo] at hsplit
  have hcards : Fintype.card (Occurrence n s) = 2 * Fintype.card (Edge D c) := by
    calc
      _ = Fintype.card (Edge D c) * 2 := hcard.symm
      _ = _ := Nat.mul_comm _ _
  rw [hcards] at hsum
  omega

/-- Start and owner together identify a dart. -/
theorem same_start_owner (a b : Occurrence n s)
    (hs : D.start a = D.start b) (ho : a.1 = b.1) : a = b := by
  rcases a with ⟨i,a⟩
  rcases b with ⟨j,b⟩
  change i = j at ho
  subst j
  have he : a = b := D.start_injective i hs
  subst b
  rfl

/-- Compare the outgoing indicator sum with the vertex fiber's cardinality. -/
theorem degree_eq_card (p : Plane) :
    degree D p = Nat.card {d : Occurrence n s // D.start d = p} := by
  classical
  let T : Finset (Occurrence n s) := Finset.univ.filter (fun d => D.start d = p)
  letI : Fintype {d : Occurrence n s // D.start d = p} := Fintype.ofFinite _
  let e : ↥T ≃ {d : Occurrence n s // D.start d = p} :=
    { toFun := fun d => ⟨d.val,(Finset.mem_filter.mp d.property).2⟩
      invFun := fun d => ⟨d.val,Finset.mem_filter.mpr ⟨Finset.mem_univ _,d.property⟩⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hT : degree D p = T.card := by
    unfold degree
    rw [← Finset.sum_filter]
    simp [T]
  rw [hT,← Fintype.card_coe T,Fintype.card_congr e,Nat.card_eq_fintype_card]

section Exterior
variable {A : Type*} [Fintype A]
  {n' : Option A → ℕ} {v' : ∀ i, Fin (n' i) → Plane}
  {s' : ∀ i, Fin (n' i) → Finset ℝ} {Q' : Option A → Set Plane}
  (D' : Data n' v' s' Q')

/-- A port is an outgoing internal half-edge, not an exterior edge. -/
def ports (p : Plane) : ℕ := by
  classical
  exact ∑ d : Occurrence n' s', if D'.start d = p ∧ d.1 ≠ none ∧
    (D'.twin d).1 ≠ none then 1 else 0

/-- A vertex on the exterior face has precisely two boundary half-edges.
The second one is rho^-1 of the unique exterior-owned outgoing dart. -/
theorem exterior_ports (p : Plane) (a : Occurrence n' s')
    (ha : D'.start a = p) (hao : a.1 = none) :
    ports D' p = degree D' p - 2 := by
  classical
  let b := D'.rho.symm a
  have hr : D'.rho b = a := D'.rho.apply_symm_apply a
  have hb : D'.start b = p := by
    rw [← D'.rho_start b,hr,ha]
  have hbo : (D'.twin b).1 = none := by
    change (D'.rho b).1 = none
    rw [hr,hao]
  have hna : (D'.twin a).1 ≠ none := by
    rw [← hao]
    exact D'.twin_other a
  have hnb : b.1 ≠ none := by
    rw [← hbo]
    exact (D'.twin_other b).symm
  have hne : a ≠ b := by
    intro h
    apply hnb
    rw [← h]
    exact hao
  have hx (d : Occurrence n' s') : D'.start d = p ∧ d.1 = none ↔ d = a := by
    constructor
    · intro h
      exact same_start_owner D' d a (h.1.trans ha.symm) (h.2.trans hao.symm)
    · rintro rfl
      exact ⟨ha,hao⟩
  have hy (d : Occurrence n' s') :
      D'.start d = p ∧ (D'.twin d).1 = none ↔ d = b := by
    constructor
    · intro h
      apply D'.rho.injective
      have hh : D'.rho d = a := same_start_owner D' _ a
        ((D'.rho_start d).trans (h.1.trans ha.symm)) (h.2.trans hao.symm)
      rw [hh,hr]
    · rintro rfl
      exact ⟨hb,hbo⟩
  have hsplit (d : Occurrence n' s') :
      (if D'.start d = p then (1 : ℕ) else 0) =
        (if D'.start d = p ∧ d.1 ≠ none ∧ (D'.twin d).1 ≠ none then 1 else 0) +
          (if d = a then 1 else 0) + (if d = b then 1 else 0) := by
    by_cases hd : d = a
    · subst d
      simp [ha,hao,hne]
    · by_cases he : d = b
      · subst d
        simp [hb,hbo,Ne.symm hne]
      · by_cases hp : D'.start d = p
        · have h1 : d.1 ≠ none := fun h => hd ((hx d).mp ⟨hp,h⟩)
          have h2 : (D'.twin d).1 ≠ none := fun h => he ((hy d).mp ⟨hp,h⟩)
          simp [hd,he,hp,h1,h2]
        · simp [hd,he,hp]
  have hsum : degree D' p = ports D' p + 1 + 1 := by
    unfold degree ports
    simp_rw [hsplit,Finset.sum_add_distrib]
    rw [Fintype.sum_ite_eq' a (fun _ => (1 : ℕ)),
      Fintype.sum_ite_eq' b (fun _ => (1 : ℕ))]
  omega

/-- Boundary detection is defined by the actual exterior face, not a
separate geometric test or a choice of an independent boundary witness. -/
def onExterior (p : Plane) : Prop :=
  ∃ d : Occurrence n' s', D'.start d = p ∧ d.1 = none

theorem exterior_iff_frontier (V' : Finset Plane)
    (hb : ∀ i, frontier (Q' i) = ⋃ k, ProblemStatement.edge (v' i) k)
    (hex : ∀ i k t, t ∈ s' i k ↔ 0 ≤ t ∧ t ≤ 1 ∧
      edgePoint (v' i k) (v' i (ProblemStatement.next k)) t ∈ V')
    (hvmem : ∀ i k, v' i k ∈ V')
    (p : Plane) (hp : p ∈ V') :
    onExterior D' p ↔ p ∈ frontier (Q' none) := by
  constructor
  · rintro ⟨d,hd,ho⟩
    have h := cell_boundary V' hb hex d (endpoint_membership D' V' hex d).1.1
    simpa only [hd,ho] using h
  · intro h
    obtain ⟨d,ho,hd⟩ := incident_owner D' V' hb hex hvmem none p hp h
    exact ⟨d,hd,ho⟩

theorem degree_interior_le (p : Plane) (hp : ¬ onExterior D' p) :
    degree D' p ≤ Fintype.card A := by
  classical
  letI : Fintype {d : Occurrence n' s' // D'.start d = p} := Fintype.ofFinite _
  let f : {d : Occurrence n' s' // D'.start d = p} → {i : Option A // i ≠ none} :=
    fun d => ⟨d.val.1,fun h => hp ⟨d.val,d.property,h⟩⟩
  have hf : Function.Injective f := by
    intro a b hab
    apply Subtype.ext
    exact same_start_owner D' _ _ (a.property.trans b.property.symm) (congrArg Subtype.val hab)
  have hle := Fintype.card_le_of_injective f hf
  have hcard := ReducedIncidence.root_card (none : Option A)
  rw [Fintype.card_option] at hcard
  rw [degree_eq_card,Nat.card_eq_fintype_card]
  omega

/-- b counts ports, including both endpoints of internal edges between
exterior vertices. q counts interior trivalent vertices only. -/
def bCount (V' : Finset Plane) : ℕ := by
  classical
  exact ∑ p : ↥V', if onExterior D' p.val then ports D' p.val else 0

def qCount (V' : Finset Plane) : ℕ := by
  classical
  exact ∑ p : ↥V', if ¬ onExterior D' p.val ∧ degree D' p.val = 3 then 1 else 0

theorem split_surplus (V' : Finset Plane)
    (hrange : Set.range D'.start = (V' : Set Plane))
    (hthree : Fintype.card A = 3) :
    (∑ p : ↥V', (degree D' p.val - 2)) = bCount D' V' + qCount D' V' := by
  classical
  have h (p : ↥V') :
      degree D' p.val - 2 =
        (if onExterior D' p.val then ports D' p.val else 0) +
        (if ¬ onExterior D' p.val ∧ degree D' p.val = 3 then 1 else 0) := by
    by_cases ho : onExterior D' p.val
    · obtain ⟨d,hd,hn⟩ := ho
      have hp := exterior_ports D' p.val d hd hn
      have ho' : onExterior D' p.val := ⟨d,hd,hn⟩
      simp [ho',hp]
    · have hp : p.val ∈ Set.range D'.start := by rw [hrange]; exact p.property
      obtain ⟨d,hd⟩ := hp
      have hlow := degree_ge_two D' p.val d hd
      have hhigh := degree_interior_le D' p.val ho
      rw [hthree] at hhigh
      by_cases he : degree D' p.val = 3
      · simp [ho,he]
      · have he' : degree D' p.val = 2 := by omega
        simp [ho,he']
  unfold bCount qCount
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl (fun p _ => h p)

theorem kernel_count (V' : Finset Plane)
    (hrange : Set.range D'.start = (V' : Set Plane))
    (hthree : Fintype.card A = 3)
    (hsur : (∑ p : ↥V', (degree D' p.val - 2)) + 2 = 2 * Fintype.card A) :
    bCount D' V' + qCount D' V' = 4 := by
  rw [split_surplus D' V' hrange hthree,hthree] at hsur
  omega

end Exterior

/-- Original-dissection Euler and surplus, on the same graph witness.
All geometric premises are produced by dissection_edge_graph and the
boundary witnesses it returns, not added to SimplePolygon. -/
theorem dissection_euler_surplus {A : Type*} [Fintype A]
    (X : Set Plane) (P : A → Set Plane)
    (hX : ProblemStatement.SimplePolygon X)
    (hP : ∀ i, ProblemStatement.SimplePolygon (P i))
    (hcover : (⋃ i, P i) = X)
    (hdis : Pairwise (fun i j => Disjoint (interior (P i)) (interior (P j)))) :
    ∃ n : Option A → ℕ, ∃ v : ∀ i, Fin (n i) → Plane,
    ∃ s : ∀ i, Fin (n i) → Finset ℝ,
    ∃ D : Data n v s (CommonEdgeOwners.withExterior X P), ∃ c : ℝ,
    ∃ V : Finset Plane, ∃ hends : ∀ d, D.start d ∈ V ∧ D.finish d ∈ V,
      (∀ i, 3 ≤ n i) ∧
      (∀ i, Function.Injective (v i)) ∧
      (∀ i, frontier (CommonEdgeOwners.withExterior X P i) =
        ⋃ k, ProblemStatement.edge (v i) k) ∧
      (∀ i k l, k ≠ l → ∀ x ∈ ProblemStatement.edge (v i) k ∩ ProblemStatement.edge (v i) l,
        (x = v i k ∨ x = v i (ProblemStatement.next k)) ∧
        (x = v i l ∨ x = v i (ProblemStatement.next l))) ∧
      (∀ i k t, t ∈ s i k ↔ 0 ≤ t ∧ t ≤ 1 ∧
        edgePoint (v i k) (v i (ProblemStatement.next k)) t ∈ V) ∧
      (∀ i k, v i k ∈ V) ∧
      (∀ d, shearX c (D.start d) ≠ shearX c (D.finish d)) ∧
      Set.range D.start = (V : Set Plane) ∧
      (∀ a b, D.start a = D.start b → ∃ m : ℕ,
        ((D.rho : Occurrence n s → Occurrence n s)^[m]) a = b) ∧
      (∀ a b, Relation.ReflTransGen
        (fun p q : Plane => ∃ d, D.start d = p ∧ D.finish d = q)
        (D.start a) (D.start b)) ∧
      (∀ e f : Edge D c, f ≠ e →
        edgePoint (D.start e.val) (D.finish e.val) (1/2) ∉
          edgeSet (D.start f.val) (D.finish f.val)) ∧
      (∀ a b, Relation.ReflTransGen
        (ReducedIncidence.Adj (source D c V hends) (target D c V hends)) a b) ∧
      Fintype.card (Option A) + Fintype.card ↥V = Fintype.card (Edge D c) + 2 ∧
      (∑ p : ↥V, (degree D p.val - 2)) + 2 = 2 * Fintype.card A ∧
      (Fintype.card A = 3 → bCount D V + qCount D V = 4) := by
  classical
  obtain ⟨n,v,s,D,c,V,hends,hn,hv,hb,hs,hex,hvmem,hnv,hrange,hrot,hreach,hoff,hconn⟩ :=
    dissection_edge_graph X P hX hP hcover hdis
  obtain ⟨hc,hreg,_,hpair⟩ := CommonEdgeOwners.withExterior_data X P hX hP hcover hdis
  have hbound (i : Option A) : ProblemStatement.SimpleBoundary (CommonEdgeOwners.withExterior X P i) :=
    ⟨n i,hn i,v i,hv i,hb i,hs i⟩
  let r : ↥V := ⟨v none ⟨0,by have h := hn none; omega⟩, hvmem _ _⟩
  have he := euler D c hnv V hends hn hb hex hvmem hbound hc hreg hpair hrot hreach hoff hconn r none
  have hsur := degree_surplus D c hnv V hends hrange he
  rw [Fintype.card_option] at hsur
  have hsur' : (∑ p : ↥V, (degree D p.val - 2)) + 2 = 2 * Fintype.card A := by omega
  exact ⟨n,v,s,D,c,V,hends,hn,hv,hb,hs,hex,hvmem,hnv,hrange,hrot,hreach,hoff,hconn,he,hsur',
    fun hthree => kernel_count D V hrange hthree hsur'⟩

end
end PolygonDissection.CellKernelCount
end

section
-- Source: PolygonDissection/CellAngularFiber.lean
-- Modified for Lean 4.32.2 by the RegularJordan port; upstream 757b4a18, Apache-2.0.
-- import hoisted: import PolygonDissection.CellAngleArc
-- import hoisted: import PolygonDissection.DirectedAngle
-- import hoisted: import PolygonDissection.CellKernelCount
-- import hoisted: import PolygonDissection.LocalCyclicOrder

/-! Local angular keys on the original outgoing occurrence fiber.
Only the geometric empty-open-arc obligation is left to the circle
localization argument. Draft pending build. -/
namespace PolygonDissection.CellAngularFiber
open Set AffineSectorTransport GeometricSubdivision
open CellOwnerWitness CellFaceOrder CellOrientation DirectedCells
open CellKernelCount CellAngleArc DirectedAngle
noncomputable section
open scoped BigOperators

/-- Common directed rays have the same local left half-plane.
This uses side germs at arbitrary strict parameters, not an
independent matching of cells or their endpoints. -/
theorem same_ray_left_overlap (P Q : Set Plane) (a b c : Plane)
    (hab : a≠b) (k : ℝ) (hk : 0<k)
    (hx : c.1-a.1=k*(b.1-a.1))
    (hy : c.2-a.2=k*(b.2-a.2))
    (hP : ∀ t : ℝ, 0<t → t<1 →
      SideAt P a b (edgePoint a b t) true)
    (hQ : ∀ t : ℝ, 0<t → t<1 →
      SideAt Q a c (edgePoint a c t) true) :
    ∃ z, z∈interior P ∧ z∈interior Q := by
  let t := min k 1 / 2
  have ht : 0<t := half_pos (lt_min hk zero_lt_one)
  have ht1 : t<1 := by
    have h := min_le_right k (1:ℝ)
    dsimp [t]
    linarith
  have htk : t<k := by
    have h := min_le_left k (1:ℝ)
    dsimp [t]
    linarith
  let w := t/k
  have hw : 0<w := div_pos ht hk
  have hw1 : w<1 := (div_lt_one hk).mpr htk
  have htw : w*k=t := div_mul_cancel₀ t hk.ne'
  have he : edgePoint a c w=edgePoint a b t := by
    apply Prod.ext
    · change a.1+w*(c.1-a.1)=a.1+t*(b.1-a.1)
      rw [hx,← mul_assoc,htw]
    · change a.2+w*(c.2-a.2)=a.2+t*(b.2-a.2)
      rw [hy,← mul_assoc,htw]
  obtain ⟨U,hU,hp,hi⟩ := hP t ht ht1
  obtain ⟨W,hW,hq,hj⟩ := hQ w hw hw1
  rw [he] at hq
  obtain ⟨z,hz,hpos⟩ := positive_sample a b t hab (U∩W)
    (hU.inter hW) ⟨hp,hq⟩
  have hs : signedLine a c z=k*signedLine a b z := by
    unfold signedLine det
    try dsimp only
    rw [hx,hy]
    ring
  refine ⟨z,(hi z hz.1).mpr hpos,(hj z hz.2).mpr ?_⟩
  rw [hs]
  exact mul_pos hk hpos

variable {I : Type*} [Fintype I] {n : I → ℕ}
  {v : ∀ i, Fin (n i) → Plane} {s : ∀ i, Fin (n i) → Finset ℝ}
  {Q : I → Set Plane}
  (D : Data n v s Q)

def ray (d : Occurrence n s) : ℂ :=
  ⟨(D.finish d).1-(D.start d).1,(D.finish d).2-(D.start d).2⟩

theorem ray_ne (d : Occurrence n s) : ray D d≠0 := by
  intro h
  have hx := congrArg Complex.re h
  have hy := congrArg Complex.im h
  have he : D.start d=D.finish d := by
    apply Prod.ext
    · change (D.finish d).1-(D.start d).1=0 at hx
      exact (sub_eq_zero.mp hx).symm
    · change (D.finish d).2-(D.start d).2=0 at hy
      exact (sub_eq_zero.mp hy).symm
  exact D.nondegenerate d.1 d.2 he

/-- Distinct raw outgoing darts cannot have equal angular keys.
The proof is independent of the full two-owner cell decomposition:
same-direction left germs would give intersecting interiors. -/
theorem arg_injective_at_vertex
    (hleft : ∀ (d : Occurrence n s) (t : ℝ), 0<t → t<1 →
      SideAt (Q d.1) (D.start d) (D.finish d)
        (edgePoint (D.start d) (D.finish d) t) true)
    (hdis : Pairwise (fun i j => Disjoint (interior (Q i)) (interior (Q j))))
    (p : Plane) :
    Function.Injective (fun d : {d : Occurrence n s // D.start d=p} =>
      Complex.arg (ray D d.val)) := by
  intro d e he
  have hscale := (Complex.arg_eq_arg_iff (ray_ne D d.val) (ray_ne D e.val)).mp he
  rw [← Complex.ofReal_div] at hscale
  let k : ℝ := ‖ray D e.val‖/‖ray D d.val‖
  have hk : 0<k := div_pos (norm_pos_iff.mpr (ray_ne D e.val))
    (norm_pos_iff.mpr (ray_ne D d.val))
  have hx := congrArg Complex.re hscale
  have hy := congrArg Complex.im hscale
  simp only [Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,
    zero_mul,sub_zero,zero_add,add_zero] at hx hy
  change k*((D.finish d.val).1-(D.start d.val).1)=
    (D.finish e.val).1-(D.start e.val).1 at hx
  change k*((D.finish d.val).2-(D.start d.val).2)=
    (D.finish e.val).2-(D.start e.val).2 at hy
  rw [d.property,e.property] at hx hy
  have hp : p≠D.finish d.val := by
    exact fun h => D.nondegenerate d.val.1 d.val.2 (d.property.trans h)
  have hl := hleft d.val
  have hr := hleft e.val
  rw [d.property] at hl
  rw [e.property] at hr
  obtain ⟨z,hz,hz'⟩ := same_ray_left_overlap (Q d.val.1) (Q e.val.1)
    p (D.finish d.val) (D.finish e.val) hp k hk hx.symm hy.symm hl hr
  have ho : d.val.1=e.val.1 := by
    by_cases hh : d.val.1=e.val.1
    · exact hh
    · exact (Set.disjoint_left.mp (hdis hh) hz hz').elim
  apply Subtype.ext
  exact same_start_owner D _ _ (d.property.trans e.property.symm) ho

abbrev Fiber (p : Plane) := {d : Occurrence n s // D.start d=p}

def angleKey (p : Plane) (d : Fiber D p) : ℝ := Complex.arg (ray D d.val)

/-- The interior sector of owner d.1 goes from d to rho^-1 d,
because the incoming face edge has been reversed. -/
def ccw (p : Plane) (d : Fiber D p) : Fiber D p :=
  ⟨D.rho.symm d.val,by
    have h := D.rho_start (D.rho.symm d.val)
    rw [D.rho.apply_symm_apply] at h
    exact h.symm.trans d.property⟩

theorem ccw_ne (p : Plane) (d : Fiber D p) : ccw D p d≠d := by
  intro h
  have he := congrArg Subtype.val h
  change D.rho.symm d.val=d.val at he
  have hf := congrArg D.rho he
  rw [D.rho.apply_symm_apply] at hf
  exact D.rho_ne d.val hf.symm

def sectorAngle (p : Plane) (d : Fiber D p) : ℝ :=
  turn (ray D d.val) (ray D (ccw D p d).val)

theorem sectorAngle_eq_gap (p : Plane) (d : Fiber D p) :
    sectorAngle D p d=LocalCyclicOrder.gap (2*Real.pi)
      (angleKey D p) d (ccw D p d) := rfl

/-- The angular sum uses the existing finite-order theorem. Its one
remaining geometric premise is absence of an intermediate ray in the
actual owner's open arc. No classification of rotation systems. -/
theorem local_angle_sum (p : Plane) [Fintype (Fiber D p)] [Nonempty (Fiber D p)]
    (hinj : Function.Injective (angleKey D p))
    (hskip : ∀ d e : Fiber D p, ¬ (0<turn (ray D d.val) (ray D e.val) ∧
      turn (ray D d.val) (ray D e.val)<sectorAngle D p d)) :
    (∑ d : Fiber D p, sectorAngle D p d)=2*Real.pi := by
  have hspan (d e : Fiber D p) : angleKey D p d-angleKey D p e<2*Real.pi := by
    have hd := Complex.arg_mem_Ioc (ray D d.val)
    have he := Complex.arg_mem_Ioc (ray D e.val)
    unfold angleKey
    linarith [hd.2,he.1]
  have hg := LocalCyclicOrder.sum_gaps (2*Real.pi) (angleKey D p) (ccw D p)
    hinj hspan (ccw_ne D p) hskip
  simpa only [sectorAngle_eq_gap] using hg

end
end PolygonDissection.CellAngularFiber
end

section
-- Source: PolygonDissection/CellKernelPorts.lean
-- import hoisted: import PolygonDissection.CellKernelCount

/-! Recovery draft for the cut argument. Requires Lean verification. -/
open Set
open scoped BigOperators
namespace PolygonDissection.CellKernelPorts
open CellOwnerWitness CellFaceOrder DirectedCells CellIncidence CellEdgeGraph CellKernelCount
open AffineSectorTransport GeometricSubdivision LocalPolygonGeometry
noncomputable section
local instance (p : Prop) : Decidable p := Classical.propDecidable p

variable {I : Type*} [Fintype I] {n : I → ℕ} {v : ∀ i, Fin (n i) → Plane}
  {s : ∀ i, Fin (n i) → Finset ℝ} {Q : I → Set Plane}

local instance : Fintype (Occurrence n s) := Fintype.ofFinite _

variable (D : Data n v s Q)

/-- Leaving a vertex subset along a face must be followed by an entry
along the same face. This only uses the already checked face orbit. -/
theorem face_cut_return (R : Plane → Prop) (d : Occurrence n s)
    (hs : R (D.start d)) (hf : ¬ R (D.finish d)) :
    ∃ e : Occurrence n s, e.1 = d.1 ∧ ¬ R (D.start e) ∧ R (D.finish e) := by
  classical
  by_contra h
  have hstep (a : FaceCell (s d.1)) (ha : ¬ R (D.start ⟨d.1,a⟩)) :
      ¬ R (D.start ⟨d.1,D.face d.1 a⟩) := by
    intro hb
    apply h
    refine ⟨⟨d.1,a⟩,rfl,ha,?_⟩
    change R (D.start (D.phi ⟨d.1,a⟩)) at hb
    simpa only [D.phi_endpoint] using hb
  let a := D.face d.1 d.2
  have ha : ¬ R (D.start ⟨d.1,a⟩) := by
    change ¬ R (D.start (D.phi d))
    simpa only [D.phi_endpoint] using hf
  have hi (m : ℕ) :
      ¬ R (D.start ⟨d.1,((D.face d.1 : FaceCell (s d.1) → FaceCell (s d.1))^[m]) a⟩) := by
    induction m with
    | zero => exact ha
    | succ m ih =>
      rw [Function.iterate_succ_apply']
      exact hstep _ ih
  obtain ⟨m,hm⟩ := D.reaches d.1 a d.2
  have hh := hi m
  rw [hm] at hh
  exact hh hs

/-- Any directed walk from inside a vertex subset to outside has a
leaving dart. No simple-path extraction is required. -/
theorem walk_cut (R : Plane → Prop) {p q : Plane}
    (h : Relation.ReflTransGen
      (fun x y : Plane => ∃ d, D.start d = x ∧ D.finish d = y) p q)
    (hp : R p) (hq : ¬ R q) :
    ∃ d : Occurrence n s, R (D.start d) ∧ ¬ R (D.finish d) := by
  classical
  by_contra hnone
  have lift (x y : Plane)
      (hw : Relation.ReflTransGen
        (fun x y : Plane => ∃ d, D.start d = x ∧ D.finish d = y) x y)
      (hx : R x) : R y := by
    induction hw with
    | refl => exact hx
    | @tail y z _ hstep ih =>
      obtain ⟨d,hd,hf⟩ := hstep
      by_contra hz
      apply hnone
      exact ⟨d,by rw [hd]; exact ih,by rw [hf]; exact hz⟩
  exact hq (lift p q h hp)

section Exterior
variable {A : Type*} [Fintype A]
  {n' : Option A → ℕ} {v' : ∀ i, Fin (n' i) → Plane}
  {s' : ∀ i, Fin (n' i) → Finset ℝ} {Q' : Option A → Set Plane}
  (D' : Data n' v' s' Q')

/-- A cut edge cannot be an exterior edge: both endpoints of every
exterior-owned dart lie on the exterior face. -/
theorem cut_port (d : Occurrence n' s')
    (hf : ¬ onExterior D' (D'.finish d)) :
    d.1 ≠ none ∧ (D'.twin d).1 ≠ none := by
  constructor
  · intro h
    exact hf ⟨D'.phi d,D'.phi_endpoint d,h⟩
  · intro h
    exact hf ⟨D'.twin d,twin_start D' d,h⟩

/-- Count ports by outgoing darts rather than by vertices. The two
endpoints of an internal edge lying on the boundary count separately. -/
theorem bCount_darts (V' : Finset Plane)
    (hends : ∀ d, D'.start d ∈ V') :
    bCount D' V' = ∑ d : Occurrence n' s',
      if onExterior D' (D'.start d) ∧ d.1 ≠ none ∧ (D'.twin d).1 ≠ none then 1 else 0 := by
  classical
  unfold bCount ports
  have hmove (p : ↥V') :
      (if onExterior D' p.val then
        (∑ d : Occurrence n' s', if D'.start d = p.val ∧ d.1 ≠ none ∧
          (D'.twin d).1 ≠ none then (1 : ℕ) else 0) else 0) =
      ∑ d : Occurrence n' s', if onExterior D' p.val ∧ D'.start d = p.val ∧
        d.1 ≠ none ∧ (D'.twin d).1 ≠ none then 1 else 0 := by
    by_cases h : onExterior D' p.val <;> simp [h]
  simp_rw [hmove]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro d _
  let p₀ : ↥V' := ⟨D'.start d,hends d⟩
  rw [Finset.sum_eq_single p₀]
  · simp [p₀]
  · intro b _ hb
    have hne : D'.start d ≠ b.val := fun h => hb (Subtype.ext h.symm)
    simp [hne]
  · simp

/-- The lower bound does not require vertex-deleted connectivity or a
general theorem on bridges. One cut edge and its same-face return give
two different outgoing ports. -/
theorem two_ports (V' : Finset Plane)
    (hends : ∀ d, D'.start d ∈ V')
    (hreach : ∀ a b, Relation.ReflTransGen
      (fun p q : Plane => ∃ d, D'.start d = p ∧ D'.finish d = q)
      (D'.start a) (D'.start b))
    (a b : Occurrence n' s')
    (ha : onExterior D' (D'.start a))
    (hb : ¬ onExterior D' (D'.start b)) :
    2 ≤ bCount D' V' := by
  classical
  obtain ⟨d,hd,hf⟩ := walk_cut D' (onExterior D') (hreach a b) ha hb
  obtain ⟨e,heo,hes,hef⟩ := face_cut_return D' (onExterior D') d hd hf
  let f := D'.twin e
  have hfs : onExterior D' (D'.start f) := by
    change onExterior D' (D'.start (D'.twin e))
    rwa [twin_start]
  have hff : ¬ onExterior D' (D'.finish f) := by
    change ¬ onExterior D' (D'.finish (D'.twin e))
    rwa [twin_finish]
  have hdp := cut_port D' d hf
  have hfp := cut_port D' f hff
  have hne : d ≠ f := by
    intro h
    exact D'.twin_other e ((congrArg Sigma.fst h).symm.trans heo.symm)
  have h (x : Occurrence n' s') :
      (if x = d then (1 : ℕ) else 0) + (if x = f then 1 else 0) ≤
        (if onExterior D' (D'.start x) ∧ x.1 ≠ none ∧
          (D'.twin x).1 ≠ none then 1 else 0) := by
    by_cases hx : x = d
    · subst x
      simp [hd,hdp.1,hdp.2,hne]
    · by_cases hy : x = f
      · subst x
        simp [hfs,hfp.1,hfp.2,Ne.symm hne]
      · simp [hx,hy]
  have hh := Finset.sum_le_sum (s := Finset.univ) (fun x _ => h x)
  rw [Finset.sum_add_distrib,Fintype.sum_ite_eq' d (fun _ => (1 : ℕ)),
    Fintype.sum_ite_eq' f (fun _ => (1 : ℕ)),← bCount_darts D' V' hends] at hh
  exact hh

theorem kernel_ports_ge_two (V' : Finset Plane)
    (hends : ∀ d, D'.start d ∈ V')
    (hrange : Set.range D'.start = (V' : Set Plane))
    (hreach : ∀ a b, Relation.ReflTransGen
      (fun p q : Plane => ∃ d, D'.start d = p ∧ D'.finish d = q)
      (D'.start a) (D'.start b))
    (a : Occurrence n' s') (ha : a.1 = none)
    (hcount : bCount D' V' + qCount D' V' = 4) :
    2 ≤ bCount D' V' := by
  classical
  by_contra hlow
  have hinner : ∃ p : ↥V', ¬ onExterior D' p.val := by
    by_contra hn
    have hall (p : ↥V') : onExterior D' p.val := by
      by_contra hh
      exact hn ⟨p,hh⟩
    have hq : qCount D' V' = 0 := by simp [qCount,hall]
    omega
  obtain ⟨p,hp⟩ := hinner
  have hm : p.val ∈ Set.range D'.start := by rw [hrange]; exact p.property
  obtain ⟨b,hb⟩ := hm
  have h := two_ports D' V' hends hreach a b ⟨a,rfl,ha⟩ (by rw [hb]; exact hp)
  exact hlow h

end Exterior
end
end PolygonDissection.CellKernelPorts
end

section
-- Source: PolygonDissection/CellKernelRetained.lean
-- import hoisted: import PolygonDissection.CellKernelCount

/-! Independent next-stage draft: degree-two vertices and retained faces.
Not part of the first recovery CI batch. -/
open Set
open scoped BigOperators
namespace PolygonDissection.CellKernelRetained
open CellOwnerWitness CellFaceOrder DirectedCells CellIncidence CellEdgeGraph CellKernelCount
open AffineSectorTransport GeometricSubdivision LocalPolygonGeometry
noncomputable section

variable {I : Type*} [Fintype I] {n : I → ℕ} {v : ∀ i, Fin (n i) → Plane}
  {s : ∀ i, Fin (n i) → Finset ℝ} {Q : I → Set Plane}

local instance : Fintype (Occurrence n s) := Fintype.ofFinite _
variable (D : Data n v s Q)

/-- At a degree-two vertex, the two distinct outgoing darts are precisely
a and rho a. No ray ordering beyond the checked rotation is needed. -/
theorem degree_two_outgoing (a b : Occurrence n s)
    (hs : D.start b = D.start a) (hd : degree D (D.start a) = 2) :
    b = a ∨ b = D.rho a := by
  classical
  by_contra hn
  have hba : b ≠ a := fun h => hn (Or.inl h)
  have hbr : b ≠ D.rho a := fun h => hn (Or.inr h)
  have hra := D.rho_ne a
  have h (d : Occurrence n s) :
      (if d = a then (1 : ℕ) else 0) +
        (if d = D.rho a then 1 else 0) + (if d = b then 1 else 0) ≤
        (if D.start d = D.start a then 1 else 0) := by
    by_cases h₁ : d = a
    · subst d
      simp [Ne.symm hra,Ne.symm hba]
    · by_cases h₂ : d = D.rho a
      · subst d
        simp [hra,Ne.symm hbr,D.rho_start]
      · by_cases h₃ : d = b
        · subst d
          simp [hba,hbr,hs]
        · simp [h₁,h₂,h₃]
  have hh := Finset.sum_le_sum (s := Finset.univ) (fun d _ => h d)
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,
    Fintype.sum_ite_eq' a (fun _ => (1 : ℕ)),
    Fintype.sum_ite_eq' (D.rho a) (fun _ => (1 : ℕ)),
    Fintype.sum_ite_eq' b (fun _ => (1 : ℕ))] at hh
  change 1 + 1 + 1 ≤ degree D (D.start a) at hh
  omega

theorem degree_two_rotation (a : Occurrence n s)
    (hd : degree D (D.start a) = 2) :
    D.rho (D.rho a) = a := by
  have hs : D.start (D.rho (D.rho a)) = D.start a := by
    rw [D.rho_start,D.rho_start]
  rcases degree_two_outgoing D a (D.rho (D.rho a)) hs hd with h|h
  · exact h
  · exact (D.rho_ne (D.rho a) h).elim

/-- Reversal of one adjacent pair through a removed vertex.
This is the local rule needed for reversing an entire retained interval. -/
theorem reverse_step (a b : Occurrence n s) (hab : D.phi a = b)
    (hd : degree D (D.start b) = 2) :
    D.phi (D.twin b) = D.twin a := by
  have hr : D.rho (D.twin a) = b := by
    change D.phi (D.twin (D.twin a)) = b
    rw [D.twin_involutive]
    exact hab
  have hs : D.start (D.twin a) = D.start b := by
    rw [← D.rho_start (D.twin a),hr]
  have h := degree_two_rotation D (D.twin a) (by rwa [hs])
  rw [hr] at h
  exact h

def faceVertex (i : I) (p : Plane) : Prop :=
  ∃ a : FaceCell (s i), D.start ⟨i,a⟩ = p

/-- A face whose every vertex has degree two is closed under *all*
outgoing edges, including the other-owned dart at each vertex. -/
theorem degree_two_face_closed (i : I)
    (hdegree : ∀ a : FaceCell (s i), degree D (D.start ⟨i,a⟩) = 2)
    (e : Occurrence n s) (he : faceVertex D i (D.start e)) :
    faceVertex D i (D.finish e) := by
  obtain ⟨a,ha⟩ := he
  let prev : Occurrence n s := ⟨i,(D.face i).symm a⟩
  let b := D.twin prev
  have hp : D.phi prev = (⟨i,a⟩ : Occurrence n s) := by
    change (⟨i,D.face i ((D.face i).symm a)⟩ : Occurrence n s) = ⟨i,a⟩
    rw [Equiv.apply_symm_apply]
  have hr : D.rho b = (⟨i,a⟩ : Occurrence n s) := by
    change D.phi (D.twin (D.twin prev)) = _
    rw [D.twin_involutive]
    exact hp
  have hbs : D.start b = D.start ⟨i,a⟩ := by
    rw [← D.rho_start b,hr]
  have hbr : b = D.rho ⟨i,a⟩ := by
    rcases degree_two_outgoing D ⟨i,a⟩ b hbs (hdegree a) with h|h
    · exact (D.rho_ne b (hr.trans h.symm)).elim
    · exact h
  rcases degree_two_outgoing D ⟨i,a⟩ e ha.symm (hdegree a) with h|h
  · subst e
    exact ⟨D.face i a,D.phi_endpoint ⟨i,a⟩⟩
  · rw [← hbr] at h
    subst e
    exact ⟨(D.face i).symm a,(twin_finish D prev).symm⟩

/-- Every face intersects any nonempty retained vertex set containing
all vertices not of degree two. The same primal reachability proves
this, without a vertex-deleted graph or an auxiliary dual graph. -/
theorem every_face_hits (R : Plane → Prop)
    (hdeg : ∀ d, ¬ R (D.start d) → degree D (D.start d) = 2)
    (hreach : ∀ a b, Relation.ReflTransGen
      (fun p q : Plane => ∃ d, D.start d = p ∧ D.finish d = q)
      (D.start a) (D.start b))
    (r : Occurrence n s) (hr : R (D.start r))
    (i : I) (a : FaceCell (s i)) :
    ∃ b : FaceCell (s i), R (D.start ⟨i,b⟩) := by
  classical
  by_contra hnone
  have hn (b : FaceCell (s i)) : ¬ R (D.start ⟨i,b⟩) :=
    fun h => hnone ⟨b,h⟩
  have hc (e : Occurrence n s) :
      faceVertex D i (D.start e) → faceVertex D i (D.finish e) :=
    degree_two_face_closed D i (fun b => hdeg ⟨i,b⟩ (hn b)) e
  have lift (p q : Plane)
      (h : Relation.ReflTransGen
        (fun x y : Plane => ∃ d, D.start d = x ∧ D.finish d = y) p q)
      (hp : faceVertex D i p) : faceVertex D i q := by
    induction h with
    | refl => exact hp
    | @tail y z _ hstep ih =>
      obtain ⟨e,hs,hf⟩ := hstep
      rw [← hf]
      apply hc e
      rw [hs]
      exact ih
  obtain ⟨b,hb⟩ := lift _ _ (hreach ⟨i,a⟩ r) ⟨a,rfl⟩
  exact hn b (by rwa [hb])

end
end PolygonDissection.CellKernelRetained
end

section
-- Source: PolygonDissection/CellAngularCircle.lean
-- Modified for Lean 4.32.2 by the RegularJordan port; upstream 757b4a18, Apache-2.0.
-- import hoisted: import PolygonDissection.CellAngularFiber
-- import hoisted: import PolygonDissection.CellEdgeGraph

/-! A small circle realizes every finite angular key of an actual
vertex fiber. Only the two-cell neighborhood (already provided by
LeafIncidentRays) is passed as an interface. Draft pending build. -/
namespace PolygonDissection.CellAngularCircle
open Set AffineSectorTransport GeometricSubdivision LocalPolygonGeometry
open CellOwnerWitness CellFaceOrder CellOrientation DirectedCells
open CellIncidence CellEdgeGraph CellAngleArc CellAngularFiber DirectedAngle
noncomputable section
open scoped BigOperators

def circlePoint (p : Plane) (u : ℂ) (r t : ℝ) : Plane :=
  (p.1+r*Real.cos (Complex.arg u+t),p.2+r*Real.sin (Complex.arg u+t))

theorem circle_continuous (p : Plane) (u : ℂ) (r : ℝ) :
    Continuous (circlePoint p u r) :=
  (continuous_const.add (continuous_const.mul
    (Real.continuous_cos.comp (continuous_const.add continuous_id)))).prodMk
  (continuous_const.add (continuous_const.mul
    (Real.continuous_sin.comp (continuous_const.add continuous_id))))

theorem circle_dist_le (p : Plane) (u : ℂ) (r t : ℝ) (hr : 0<r) :
    dist (circlePoint p u r t) p≤r := by
  rw [Prod.dist_eq]
  apply max_le
  · rw [Real.dist_eq]
    change |p.1+r*Real.cos (Complex.arg u+t)-p.1|≤r
    rw [show p.1+r*Real.cos (Complex.arg u+t)-p.1 =
      r*Real.cos (Complex.arg u+t) by ring,abs_mul,abs_of_pos hr]
    simpa using mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) hr.le
  · rw [Real.dist_eq]
    change |p.2+r*Real.sin (Complex.arg u+t)-p.2|≤r
    rw [show p.2+r*Real.sin (Complex.arg u+t)-p.2 =
      r*Real.sin (Complex.arg u+t) by ring,abs_mul,abs_of_pos hr]
    simpa using mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _) hr.le

/-- Adding a positive turn to the initial argument has the same
phase as the final ray. -/
theorem turn_phase_add (u v : ℂ) :
    ((Complex.arg u+turn u v : ℝ) : Real.Angle)=Complex.arg v := by
  rw [Real.Angle.coe_add,turn_coe]
  abel

variable {I : Type*} [Fintype I] {n : I → ℕ}
  {v : ∀ i, Fin (n i) → Plane} {s : ∀ i, Fin (n i) → Finset ℝ}
  {Q : I → Set Plane} (D : Data n v s Q)

/-- The circular sample at a ray's angle is exactly its positive
radial parameter r / norm(ray). -/
theorem circle_sample (p : Plane) (d e : Fiber D p) (r : ℝ) :
    circlePoint p (ray D d.val) r (turn (ray D d.val) (ray D e.val)) =
      edgePoint p (D.finish e.val) (r/‖ray D e.val‖) := by
  have hphase := turn_phase_add (ray D d.val) (ray D e.val)
  have hc := congrArg Real.Angle.cos hphase
  have hs := congrArg Real.Angle.sin hphase
  simp only [Real.Angle.cos_coe] at hc
  simp only [Real.Angle.sin_coe] at hs
  have hn : ‖ray D e.val‖≠0 := norm_ne_zero_iff.mpr (ray_ne D e.val)
  have hcos := Complex.norm_mul_cos_arg (ray D e.val)
  have hsin := Complex.norm_mul_sin_arg (ray D e.val)
  change ‖ray D e.val‖*Real.cos (Complex.arg (ray D e.val)) =
    (D.finish e.val).1-(D.start e.val).1 at hcos
  change ‖ray D e.val‖*Real.sin (Complex.arg (ray D e.val)) =
    (D.finish e.val).2-(D.start e.val).2 at hsin
  rw [e.property] at hcos hsin
  apply Prod.ext
  · change p.1+r*Real.cos (Complex.arg (ray D d.val)+turn (ray D d.val) (ray D e.val)) =
      p.1+r/‖ray D e.val‖*((D.finish e.val).1-p.1)
    rw [hc,← hcos]
    rw [← mul_assoc,div_mul_cancel₀ _ hn]
  · change p.2+r*Real.sin (Complex.arg (ray D d.val)+turn (ray D d.val) (ray D e.val)) =
      p.2+r/‖ray D e.val‖*((D.finish e.val).2-p.2)
    rw [hs,← hsin]
    rw [← mul_assoc,div_mul_cancel₀ _ hn]

/-- Conversely a circle point lying on a closed outgoing segment
has precisely the angle of that ray. Its segment parameter cannot
be zero, because the radius is positive. -/
theorem circle_hit_angle (p : Plane) (d e : Fiber D p)
    (r t : ℝ) (hr : 0<r) (ht : 0≤t ∧ t<2*Real.pi)
    (h : circlePoint p (ray D d.val) r t∈occurrenceSet v s e.val) :
    t=turn (ray D d.val) (ray D e.val) := by
  rw [occurrence_support D e.val,e.property] at h
  obtain ⟨a,ha,he⟩ := h
  have hx := congrArg Prod.fst he
  have hy := congrArg Prod.snd he
  change p.1+a*((D.finish e.val).1-p.1) =
    p.1+r*Real.cos (Complex.arg (ray D d.val)+t) at hx
  change p.2+a*((D.finish e.val).2-p.2) =
    p.2+r*Real.sin (Complex.arg (ray D d.val)+t) at hy
  have hap : 0<a := by
    by_contra hn
    have hzero : a=0 := le_antisymm (le_of_not_gt hn) ha.1
    rw [hzero,zero_mul] at hx hy
    have hc : Real.cos (Complex.arg (ray D d.val)+t)=0 := by
      have hmul : r*Real.cos (Complex.arg (ray D d.val)+t)=0 := by linarith
      exact (mul_eq_zero.mp hmul).resolve_left hr.ne'
    have hs : Real.sin (Complex.arg (ray D d.val)+t)=0 := by
      have hmul : r*Real.sin (Complex.arg (ray D d.val)+t)=0 := by linarith
      exact (mul_eq_zero.mp hmul).resolve_left hr.ne'
    have htrig := Real.cos_sq_add_sin_sq (Complex.arg (ray D d.val)+t)
    rw [hc,hs] at htrig
    norm_num at htrig
  have hcomplex : (a:ℂ)*ray D e.val = (r:ℂ)*
      ((Real.cos (Complex.arg (ray D d.val)+t):ℂ)+
        (Real.sin (Complex.arg (ray D d.val)+t):ℂ)*Complex.I) := by
    apply Complex.ext
    · simp only [Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,
        Complex.add_re,Complex.add_im,Complex.I_re,Complex.I_im,
        mul_zero,zero_mul,zero_add,add_zero,sub_zero,mul_one]
      change a*((D.finish e.val).1-(D.start e.val).1)=_
      rw [e.property]
      linarith only [hx]
    · simp only [Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,
        Complex.add_re,Complex.add_im,Complex.I_re,Complex.I_im,
        mul_zero,zero_mul,zero_add,add_zero,sub_zero,mul_one]
      change a*((D.finish e.val).2-(D.start e.val).2)=_
      rw [e.property]
      linarith only [hy]
  have harg := congrArg (fun z : ℂ => (Complex.arg z : Real.Angle)) hcomplex
  try dsimp only at harg
  rw [Complex.arg_real_mul _ hap] at harg
  have harg' := Complex.arg_mul_cos_add_sin_mul_I_coe_angle hr
    ((Complex.arg (ray D d.val)+t : ℝ) : Real.Angle)
  simp only [Real.Angle.cos_coe,Real.Angle.sin_coe] at harg'
  rw [harg',Real.Angle.coe_add] at harg
  apply eq_of_phase ht (turn_range _ _)
  rw [turn_coe]
  apply eq_sub_of_add_eq
  rw [add_comm]
  exact harg.symm

/-- The small positive-angle sample is strictly to the left of the
initial directed segment. -/
theorem circle_left (p : Plane) (d : Fiber D p) (r t : ℝ)
    (hr : 0<r) (ht : 0<t) (htpi : t<Real.pi) :
    0<signedLine p (D.finish d.val) (circlePoint p (ray D d.val) r t) := by
  have hc := Complex.norm_mul_cos_arg (ray D d.val)
  have hs := Complex.norm_mul_sin_arg (ray D d.val)
  change ‖ray D d.val‖*Real.cos (Complex.arg (ray D d.val)) =
    (D.finish d.val).1-(D.start d.val).1 at hc
  change ‖ray D d.val‖*Real.sin (Complex.arg (ray D d.val)) =
    (D.finish d.val).2-(D.start d.val).2 at hs
  rw [d.property] at hc hs
  have he : signedLine p (D.finish d.val) (circlePoint p (ray D d.val) r t) =
      r*‖ray D d.val‖*Real.sin t := by
    unfold signedLine det circlePoint
    try dsimp only
    rw [← hc,← hs,Real.sin_add,Real.cos_add]
    have htrig := Real.cos_sq_add_sin_sq (Complex.arg (ray D d.val))
    calc
      _ = r*‖ray D d.val‖*Real.sin t *
        (Real.cos (Complex.arg (ray D d.val))^2+Real.sin (Complex.arg (ray D d.val))^2) := by ring
      _ = _ := by rw [htrig,mul_one]
  rw [he]
  exact mul_pos (mul_pos hr (norm_pos_iff.mpr (ray_ne D d.val)))
    (Real.sin_pos_of_pos_of_lt_pi ht htpi)

/-- The actual owner's open arc contains no other ray. The neighborhood
interface concerns only its two incident raw cells; it is supplied by
LeafIncidentRays on the same D. This is the last geometric premise of
the finite local angle sum. -/
theorem no_skip (p : Plane) [Fintype (Fiber D p)]
    (hinj : Function.Injective (angleKey D p))
    (hleft : ∀ (d : Occurrence n s) (t : ℝ), 0<t → t<1 →
      SideAt (Q d.1) (D.start d) (D.finish d)
        (edgePoint (D.start d) (D.finish d) t) true)
    (hc : ∀ i, IsClosed (Q i))
    (hnear : ∀ d : Fiber D p, ∃ U : Set Plane, IsOpen U ∧ p∈U ∧
      ∀ x∈U, x∈frontier (Q d.val.1) →
        x∈occurrenceSet v s d.val ∨ x∈occurrenceSet v s (ccw D p d).val)
    (havoid : ∀ i x, x∈interior (Q i) → ∀ d : Occurrence n s,
      x∉occurrenceSet v s d)
    (d e : Fiber D p) :
    ¬ (0<turn (ray D d.val) (ray D e.val) ∧
      turn (ray D d.val) (ray D e.val)<sectorAngle D p d) := by
  intro h
  classical
  let δ := sectorAngle D p d
  have hδ : 0<δ := turn_pos_of_different_rays (fun he =>
    ccw_ne D p d (hinj he.symm))
  have hδr : δ<2*Real.pi := (turn_range _ _).2
  obtain ⟨U,hU,hp,hlocal⟩ := hnear d
  obtain ⟨ε,hε,hball⟩ := Metric.isOpen_iff.mp hU p hp
  obtain ⟨m,_,hm⟩ := Finset.exists_min_image Finset.univ
    (fun x : Fiber D p => ‖ray D x.val‖) ⟨d,Finset.mem_univ d⟩
  let r := min ε ‖ray D m.val‖/2
  have hr : 0<r := half_pos (lt_min hε (norm_pos_iff.mpr (ray_ne D m.val)))
  have hre : r<ε := by
    have he := min_le_left ε ‖ray D m.val‖
    dsimp [r]
    linarith
  have hray (x : Fiber D p) : r<‖ray D x.val‖ := by
    have hm' := hm x (Finset.mem_univ x)
    have hmin := min_le_right ε ‖ray D m.val‖
    have hpos := norm_pos_iff.mpr (ray_ne D m.val)
    dsimp [r]
    linarith
  let γ := circlePoint p (ray D d.val) r
  have hγU (t : ℝ) : γ t∈U := hball
    (Metric.mem_ball.mpr (lt_of_le_of_lt (circle_dist_le p _ r t hr) hre))
  have hγ0 : γ 0=edgePoint p (D.finish d.val) (r/‖ray D d.val‖) := by
    have hzero : turn (ray D d.val) (ray D d.val)=0 :=
      (turn_zero_iff _ _).mpr rfl
    simpa only [γ,hzero] using circle_sample D p d d r
  have hl := hleft d.val (r/‖ray D d.val‖)
    (div_pos hr (norm_pos_iff.mpr (ray_ne D d.val)))
    ((div_lt_one (norm_pos_iff.mpr (ray_ne D d.val))).mpr (hray d))
  rw [d.property,← hγ0] at hl
  have hfront (t : ℝ) (ht : 0<t) (htδ : t<δ) :
      γ t∉frontier (Q d.val.1) := by
    intro hf
    rcases hlocal _ (hγU t) hf with he|he
    · have hz := circle_hit_angle D p d d r t hr ⟨ht.le,lt_trans htδ hδr⟩ he
      rw [(turn_zero_iff _ _).mpr rfl] at hz
      linarith
    · have hz := circle_hit_angle D p d (ccw D p d) r t hr
        ⟨ht.le,lt_trans htδ hδr⟩ he
      change t=δ at hz
      linarith
  have hin := arc_inside (Q d.val.1) p (D.finish d.val) γ δ
    (hc _) (circle_continuous p _ r) hδ hl hfront
    (fun t ht _ ht1 => circle_left D p d r t hr ht
      (lt_trans ht1 (by linarith [Real.two_le_pi])))
  have hmem : γ (turn (ray D d.val) (ray D e.val))∈occurrenceSet v s e.val := by
    rw [show γ (turn (ray D d.val) (ray D e.val)) =
      edgePoint p (D.finish e.val) (r/‖ray D e.val‖) from circle_sample D p d e r,
      occurrence_support D e.val,e.property]
    exact ⟨_,⟨(div_pos hr (norm_pos_iff.mpr (ray_ne D e.val))).le,
      ((div_lt_one (norm_pos_iff.mpr (ray_ne D e.val))).mpr (hray e)).le⟩,rfl⟩
  exact havoid _ _ (hin _ h.1 h.2) e.val hmem

theorem ccw_twin_prev (p : Plane) (d : Fiber D p) :
    (ccw D p d).val=D.twin (D.phi.symm d.val) := rfl

/-- The two-cell local-neighborhood theorem on the original face
transports to the outgoing fiber without reselecting its witness. -/
theorem near_to_fiber (p : Plane)
    (hnear : ∀ d : Occurrence n s, ∃ U : Set Plane, IsOpen U ∧ D.start d∈U ∧
      ∀ x∈U, x∈frontier (Q d.1) →
        x∈occurrenceSet v s d ∨ x∈occurrenceSet v s (D.phi.symm d)) :
    ∀ d : Fiber D p, ∃ U : Set Plane, IsOpen U ∧ p∈U ∧
      ∀ x∈U, x∈frontier (Q d.val.1) →
        x∈occurrenceSet v s d.val ∨ x∈occurrenceSet v s (ccw D p d).val := by
  intro d
  obtain ⟨U,hU,hp,h⟩ := hnear d.val
  rw [d.property] at hp
  refine ⟨U,hU,hp,?_⟩
  intro x hx hf
  rw [ccw_twin_prev,D.twin_cell]
  exact h x hx hf


/-- Composed numerical local sum on the same raw vertex fiber.
The only geometric interface not discharged inside this module is
the two-cell neighborhood on the original face. -/
theorem actual_fiber_angle_sum (p : Plane) [Fintype (Fiber D p)] [Nonempty (Fiber D p)]
    (hleft : ∀ (d : Occurrence n s) (t : ℝ), 0<t → t<1 →
      SideAt (Q d.1) (D.start d) (D.finish d)
        (edgePoint (D.start d) (D.finish d) t) true)
    (hc : ∀ i, IsClosed (Q i))
    (hdis : Pairwise (fun i j => Disjoint (interior (Q i)) (interior (Q j))))
    (hnear : ∀ d : Occurrence n s, ∃ U : Set Plane, IsOpen U ∧ D.start d∈U ∧
      ∀ x∈U, x∈frontier (Q d.1) →
        x∈occurrenceSet v s d ∨ x∈occurrenceSet v s (D.phi.symm d))
    (havoid : ∀ i x, x∈interior (Q i) → ∀ d : Occurrence n s,
      x∉occurrenceSet v s d) :
    (∑ d : Fiber D p, sectorAngle D p d)=2*Real.pi := by
  have hi : Function.Injective (angleKey D p) :=
    arg_injective_at_vertex D hleft hdis p
  exact local_angle_sum D p hi
    (no_skip D p hi hleft hc (near_to_fiber D p hnear) havoid)

end
end PolygonDissection.CellAngularCircle
end

section
-- Source: PolygonDissection/CellKernelIntervals.lean
-- import hoisted: import PolygonDissection.CellKernelRetained

/-! Direct retained-face intervals, indexed by the number of transitions.
Recovery draft: not yet typechecked. The underlying raw darts are not
replaced by straight chords; the index retains their actual order. -/

open Set
namespace PolygonDissection.CellKernelIntervals
open CellOwnerWitness CellFaceOrder DirectedCells CellIncidence CellEdgeGraph CellKernelCount CellKernelRetained
open AffineSectorTransport GeometricSubdivision LocalPolygonGeometry
noncomputable section

variable {I : Type*} [Fintype I] {n : I → ℕ} {v : ∀ i, Fin (n i) → Plane}
  {s : ∀ i, Fin (n i) → Finset ℝ} {Q : I → Set Plane}

variable (D : Data n v s Q) (R : Plane → Prop)

/-- A raw face block from a to l, with k transitions and k+1 darts.
Every junction strictly before the last dart's finish is removed.
The final finish is not required to be retained until interval_spec. -/
inductive Run : Occurrence n s → Occurrence n s → ℕ → Prop
  | single (a : Occurrence n s) : Run a a 0
  | step {a l : Occurrence n s} {k : ℕ}
      (h : ¬ R (D.finish a)) (tail : Run (D.phi a) l k) :
      Run a l (k+1)

theorem run_iterate {a l : Occurrence n s} {k : ℕ} (h : Run D R a l k) :
    ((D.phi : Occurrence n s → Occurrence n s)^[k]) a = l := by
  induction h with
  | single a => rfl
  | step h tail ih =>
    rw [Function.iterate_succ_apply]
    exact ih

theorem run_owner {a l : Occurrence n s} {k : ℕ} (h : Run D R a l k) :
    a.1 = l.1 := by
  induction h with
  | single a => rfl
  | step h tail ih => exact ih

theorem run_concat {a l : Occurrence n s} {k : ℕ} (h : Run D R a l k) :
    ∀ {b : Occurrence n s} {m : ℕ}, Run D R l b m → Run D R a b (m+k) := by
  induction h with
  | single a =>
    intro b m h
    simpa using h
  | step h tail ih =>
    intro b m hb
    exact Run.step h (ih hb)

theorem run_snoc {a l : Occurrence n s} {k : ℕ} (h : Run D R a l k)
    (hl : ¬ R (D.finish l)) :
    Run D R a (D.phi l) (k+1) := by
  have hh := run_concat D R h (Run.step (D := D) (R := R) hl (Run.single (D.phi l)))
  simpa only [Nat.add_comm] using hh

/-- Local degree two is exactly what lets the opposite face read the
same block in reverse. The transition count is preserved. -/
theorem run_reverse
    (hdeg : ∀ d, ¬ R (D.start d) → degree D (D.start d) = 2)
    {a l : Occurrence n s} {k : ℕ} (h : Run D R a l k) :
    Run D R (D.twin l) (D.twin a) k := by
  induction h with
  | single a => exact Run.single _
  | @step a l k hmid tail ih =>
    have hr : ¬ R (D.start (D.phi a)) := by rwa [D.phi_endpoint]
    have hlast : ¬ R (D.finish (D.twin (D.phi a))) := by rwa [twin_finish]
    have hh := run_snoc D R ih hlast
    rw [reverse_step D a (D.phi a) rfl (hdeg _ hr)] at hh
    exact hh

/-- A block that ends at a retained finish cannot be extended or
shortened to a different first retained finish. -/
theorem interval_unique {a l : Occurrence n s} {k : ℕ} (h : Run D R a l k) :
    R (D.finish l) → ∀ {l' : Occurrence n s} {k' : ℕ},
      Run D R a l' k' → R (D.finish l') → l = l' ∧ k = k' := by
  induction h with
  | single a =>
    intro hl l' k' h' hl'
    cases h' with
    | single => exact ⟨rfl,rfl⟩
    | step hmid tail => exact (hmid hl).elim
  | step hmid tail ih =>
    intro hl l' k' h' hl'
    cases h' with
    | single => exact (hmid hl').elim
    | step hmid' tail' =>
      obtain ⟨he,hk⟩ := ih hl tail' hl'
      exact ⟨he,congrArg Nat.succ hk⟩

theorem exists_interval_of_iterate (a : Occurrence n s) (m : ℕ)
    (hm : R (D.finish (((D.phi : Occurrence n s → Occurrence n s)^[m]) a))) :
    ∃ l k, Run D R a l k ∧ R (D.finish l) := by
  classical
  induction m generalizing a with
  | zero => exact ⟨a,0,Run.single a,hm⟩
  | succ m ih =>
    by_cases ha : R (D.finish a)
    · exact ⟨a,0,Run.single a,ha⟩
    · rw [Function.iterate_succ_apply] at hm
      obtain ⟨l,k,hk,hl⟩ := ih (D.phi a) hm
      exact ⟨l,k+1,Run.step ha hk,hl⟩

theorem phi_iterate (i : I) (a : FaceCell (s i)) (m : ℕ) :
    ((D.phi : Occurrence n s → Occurrence n s)^[m]) ⟨i,a⟩ =
      ⟨i,((D.face i : FaceCell (s i) → FaceCell (s i))^[m]) a⟩ := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply',ih]
    rfl

variable (hhit : ∀ i, ∃ b : FaceCell (s i), R (D.start ⟨i,b⟩))

include hhit in
theorem interval_exists (a : Occurrence n s) :
    ∃ l k, Run D R a l k ∧ R (D.finish l) := by
  rcases a with ⟨i,a⟩
  obtain ⟨b,hb⟩ := hhit i
  let p := (D.face i).symm b
  obtain ⟨m,hm⟩ := D.reaches i a p
  apply exists_interval_of_iterate D R ⟨i,a⟩ m
  rw [phi_iterate,hm,← D.phi_endpoint ⟨i,p⟩]
  change R (D.start ⟨i,D.face i ((D.face i).symm b)⟩)
  simpa only [Equiv.apply_symm_apply] using hb

/-- Choice is on a uniquely determined finite interval, not on an
independent geometric realization or a new cut graph. -/
def intervalLast (a : Occurrence n s) : Occurrence n s :=
  Classical.choose (interval_exists D R hhit a)

def intervalSteps (a : Occurrence n s) : ℕ :=
  Classical.choose (Classical.choose_spec (interval_exists D R hhit a))

theorem interval_spec (a : Occurrence n s) :
    Run D R a (intervalLast D R hhit a) (intervalSteps D R hhit a) ∧
      R (D.finish (intervalLast D R hhit a)) :=
  Classical.choose_spec (Classical.choose_spec (interval_exists D R hhit a))

/-- Each raw dart belongs to the interval whose start is the twin of
the end of the backward interval. This supplies a block label without
constructing a second path enumeration. -/
def blockStart (d : Occurrence n s) : Occurrence n s :=
  D.twin (intervalLast D R hhit (D.twin d))

theorem blockStart_retained (d : Occurrence n s) :
    R (D.start (blockStart D R hhit d)) := by
  unfold blockStart
  rw [twin_start]
  exact (interval_spec D R hhit (D.twin d)).2

theorem blockStart_prefix
    (hdeg : ∀ d, ¬ R (D.start d) → degree D (D.start d) = 2)
    (d : Occurrence n s) :
    Run D R (blockStart D R hhit d) d (intervalSteps D R hhit (D.twin d)) := by
  have h := run_reverse D R hdeg (interval_spec D R hhit (D.twin d)).1
  rw [D.twin_involutive] at h
  exact h

theorem blockStart_unique
    (hdeg : ∀ d, ¬ R (D.start d) → degree D (D.start d) = 2)
    {a d : Occurrence n s} {k : ℕ} (ha : R (D.start a))
    (h : Run D R a d k) :
    blockStart D R hhit d = a := by
  have hr := run_reverse D R hdeg h
  have hf : R (D.finish (D.twin a)) := by rwa [twin_finish]
  have he := interval_unique D R hr hf (interval_spec D R hhit (D.twin d)).1
    (interval_spec D R hhit (D.twin d)).2
  unfold blockStart
  rw [← he.1,D.twin_involutive]

abbrev Retained := {d : Occurrence n s // R (D.start d)}

def kernelTwin (a : Retained D R) : Retained D R :=
  ⟨D.twin (intervalLast D R hhit a.val),
    by rw [twin_start]; exact (interval_spec D R hhit a.val).2⟩

theorem kernelTwin_involutive
    (hdeg : ∀ d, ¬ R (D.start d) → degree D (D.start d) = 2) :
    Function.Involutive (kernelTwin D R hhit) := by
  intro a
  have hr := run_reverse D R hdeg (interval_spec D R hhit a.val).1
  have hf : R (D.finish (D.twin a.val)) := by rw [twin_finish]; exact a.property
  have he := interval_unique D R hr hf
    (interval_spec D R hhit (kernelTwin D R hhit a).val).1
    (interval_spec D R hhit (kernelTwin D R hhit a).val).2
  apply Subtype.ext
  change D.twin (intervalLast D R hhit (kernelTwin D R hhit a).val) = a.val
  rw [← he.1,D.twin_involutive]

theorem kernelTwin_other (a : Retained D R) :
    (kernelTwin D R hhit a).val.1 ≠ a.val.1 := by
  intro h
  have ho := run_owner D R (interval_spec D R hhit a.val).1
  exact D.twin_other _ (h.trans ho)

def kernelRho : Equiv.Perm (Retained D R) where
  toFun a := ⟨D.rho a.val,by rw [D.rho_start]; exact a.property⟩
  invFun a := ⟨D.rho.symm a.val,by
    rw [← D.rho_start (D.rho.symm a.val),Equiv.apply_symm_apply]
    exact a.property⟩
  left_inv a := Subtype.ext (D.rho.symm_apply_apply a.val)
  right_inv a := Subtype.ext (D.rho.apply_symm_apply a.val)

/-- The successor of a retained block is the original face successor
of its last raw dart. This is precisely rho_R ∘ twin_R. -/
theorem kernel_successor (a : Retained D R) :
    (kernelRho D R (kernelTwin D R hhit a)).val =
      D.phi (intervalLast D R hhit a.val) := by
  change D.phi (D.twin (D.twin (intervalLast D R hhit a.val))) = _
  rw [D.twin_involutive]

end
end PolygonDissection.CellKernelIntervals
end

section
-- Source: PolygonDissection/CellKernelConnectivity.lean
-- import hoisted: import PolygonDissection.CellKernelIntervals

/-! Draft: propagate labels from the suppressed kernel to the checked
raw connected graph. No independent kernel walk extraction. -/
open Set
namespace PolygonDissection.CellKernelConnectivity
open CellOwnerWitness CellFaceOrder DirectedCells CellIncidence CellEdgeGraph
open CellKernelCount CellKernelRetained CellKernelIntervals
open AffineSectorTransport GeometricSubdivision LocalPolygonGeometry
noncomputable section

variable {I : Type*} [Fintype I] {n : I → ℕ} {v : ∀ i, Fin (n i) → Plane}
  {s : ∀ i, Fin (n i) → Finset ℝ} {Q : I → Set Plane}

variable (D : Data n v s Q) (R : Plane → Prop)
  (hhit : ∀ i, ∃ b : FaceCell (s i), R (D.start ⟨i,b⟩))
  (hdeg : ∀ d, ¬ R (D.start d) → degree D (D.start d) = 2)

include hdeg

theorem block_at_retained (d : Occurrence n s) (hd : R (D.start d)) :
    blockStart D R hhit d = d :=
  blockStart_unique D R hhit hdeg hd (Run.single (D := D) (R := R) d)

theorem block_at_removed_finish (d : Occurrence n s) (hd : ¬ R (D.finish d)) :
    blockStart D R hhit (D.phi d) = blockStart D R hhit d :=
  blockStart_unique D R hhit hdeg (blockStart_retained D R hhit d)
    (run_snoc D R (blockStart_prefix D R hhit hdeg d) hd)

/-- Reversal takes the block containing d to the block containing twin d.
Their starts are the paired retained kernel darts. -/
theorem block_twin (d : Occurrence n s) :
    (kernelTwin D R hhit
      ⟨blockStart D R hhit d,blockStart_retained D R hhit d⟩).val =
      blockStart D R hhit (D.twin d) := by
  have hrun := run_concat D R (blockStart_prefix D R hhit hdeg d)
    (interval_spec D R hhit d).1
  have he := interval_unique D R hrun (interval_spec D R hhit d).2
    (interval_spec D R hhit (blockStart D R hhit d)).1
    (interval_spec D R hhit (blockStart D R hhit d)).2
  change D.twin (intervalLast D R hhit (blockStart D R hhit d)) =
    D.twin (intervalLast D R hhit (D.twin (D.twin d)))
  rw [D.twin_involutive,← he.1]

/-- The two actual owner labels are preserved through every block,
including through artificial degree-two boundary vertices. -/
theorem block_owners {a l : Occurrence n s} {k : ℕ} (h : Run D R a l k) :
    a.1 = l.1 ∧ (D.twin a).1 = (D.twin l).1 :=
  ⟨run_owner D R h,(run_owner D R (run_reverse D R hdeg h)).symm⟩

/-- The exact label-constancy interface needed by the finite classifier.
The caller numbers retained vertices, not a new graph's components. -/
theorem retained_labels_constant {B : Type*} (f : Plane → B)
    (hkernel : ∀ a : Retained D R,
      f (D.start a.val) = f (D.start (kernelTwin D R hhit a).val))
    (hrot : ∀ a b, D.start a = D.start b → ∃ m : ℕ,
      ((D.rho : Occurrence n s → Occurrence n s)^[m]) a = b)
    (hreach : ∀ a b, Relation.ReflTransGen
      (fun p q : Plane => ∃ d, D.start d = p ∧ D.finish d = q)
      (D.start a) (D.start b))
    (a b : Retained D R) :
    f (D.start a.val) = f (D.start b.val) := by
  let g : Occurrence n s → B := fun d => f (D.start (blockStart D R hhit d))
  have ht (d : Occurrence n s) : g d = g (D.twin d) := by
    have h := hkernel ⟨blockStart D R hhit d,blockStart_retained D R hhit d⟩
    rw [block_twin D R hhit hdeg d] at h
    exact h
  have hs (d : Occurrence n s) : g (D.rho d) = g d := by
    by_cases hr : R (D.start d)
    · change f (D.start (blockStart D R hhit (D.rho d))) =
        f (D.start (blockStart D R hhit d))
      have hr' : R (D.start (D.rho d)) := by rwa [D.rho_start]
      rw [block_at_retained D R hhit hdeg _ hr',
        block_at_retained D R hhit hdeg _ hr,D.rho_start]
    · have hf : ¬ R (D.finish (D.twin d)) := by rwa [twin_finish]
      change f (D.start (blockStart D R hhit (D.phi (D.twin d)))) =
        f (D.start (blockStart D R hhit d))
      rw [block_at_removed_finish D R hhit hdeg _ hf]
      exact (ht d).symm
  have hsame (d e : Occurrence n s) (he : D.start d = D.start e) : g d = g e := by
    obtain ⟨m,hm⟩ := hrot d e he
    have hi (m : ℕ) : g (((D.rho : Occurrence n s → Occurrence n s)^[m]) d) = g d := by
      induction m with
      | zero => rfl
      | succ m ih => rw [Function.iterate_succ_apply',hs,ih]
    have h := hi m
    rw [hm] at h
    exact h.symm
  have lift (p q : Plane)
      (h : Relation.ReflTransGen
        (fun x y : Plane => ∃ d, D.start d = x ∧ D.finish d = y) p q)
      (hp : ∀ d, D.start d = p → g d = g a.val) :
      ∀ e, D.start e = q → g e = g a.val := by
    induction h with
    | refl => exact hp
    | @tail y z _ hstep ih =>
      obtain ⟨d,hd,hf⟩ := hstep
      intro e he
      have hdt : D.start e = D.start (D.twin d) := he.trans (hf.symm.trans (twin_start D d).symm)
      exact (hsame e (D.twin d) hdt).trans ((ht d).symm.trans (ih d hd))
  have h := lift _ _ (hreach a.val b.val)
    (fun d hd => hsame d a.val hd) b.val rfl
  change f (D.start (blockStart D R hhit b.val)) =
    f (D.start (blockStart D R hhit a.val)) at h
  rw [block_at_retained D R hhit hdeg _ b.property,
    block_at_retained D R hhit hdeg _ a.property] at h
  exact h.symm

end
end PolygonDissection.CellKernelConnectivity
end

section
-- Source: PolygonDissection/CellKernelMarking.lean
-- import hoisted: import PolygonDissection.CellKernelIntervals
-- import hoisted: import PolygonDissection.CellKernelPorts

/-! Draft: supply the retained predicate and target corner membership from
the original boundary witness, with no minimal raw polygon representation. -/
open Set
open scoped BigOperators
namespace PolygonDissection.CellKernelMarking
open AffineSectorTransport GeometricSubdivision LocalPolygonGeometry
open CellOwnerWitness CellFaceOrder DirectedCells CellIncidence
open CellKernelCount CellKernelRetained CellKernelIntervals

noncomputable section

/-- A geometric extreme point of the closed target cannot occur only in
the interior of a raw edge. The hypothesis is intended for the actual
three or four standard target corners, not an extra dissection premise. -/
def StrictExtreme (X : Set Plane) (p : Plane) : Prop :=
  ∀ a ∈ X, ∀ b ∈ X, ∀ t : ℝ, 0 < t → t < 1 →
    edgePoint a b t = p → a = p

theorem extreme_is_raw_vertex {n : ℕ} (X : Set Plane) (v : Fin n → Plane)
    (hc : IsClosed X)
    (hb : frontier X = ⋃ k, ProblemStatement.edge v k)
    (p : Plane) (hp : p ∈ frontier X) (he : StrictExtreme X p) :
    ∃ k, v k = p := by
  rw [hb] at hp
  obtain ⟨k,hk⟩ := mem_iUnion.mp hp
  have hend (j : Fin n) : v j ∈ X := by
    have hf : v j ∈ frontier X := by
      rw [hb]
      apply mem_iUnion.mpr
      refine ⟨j,?_⟩
      rw [ProblemStatement.edge,← SimplePolygonLocal.edgeSet_eq_segment]
      exact left_endpoint_mem _ _
    rw [hc.frontier_eq] at hf
    exact hf.1
  rw [ProblemStatement.edge,← SimplePolygonLocal.edgeSet_eq_segment] at hk
  obtain ⟨t,ht,hp⟩ := hk
  by_cases h0 : t = 0
  · subst t
    exact ⟨k,by simpa [edgePoint] using hp⟩
  · by_cases h1 : t = 1
    · subst t
      exact ⟨ProblemStatement.next k,by simpa [edgePoint] using hp⟩
    · exact ⟨k,he _ (hend k) _ (hend (ProblemStatement.next k)) t
        (lt_of_le_of_ne ht.1 (Ne.symm h0)) (lt_of_le_of_ne ht.2 h1) hp⟩

/-- An endpoint of a closed real interval cannot be a strict mixture of
two distinct points of that interval. -/
theorem scalar_extreme (s a b p t : ℝ)
    (ha : 0 ≤ a ∧ a ≤ s) (hb : 0 ≤ b ∧ b ≤ s)
    (hp : p = 0 ∨ p = s) (ht : 0 < t ∧ t < 1)
    (hm : a + t*(b-a) = p) : a = p := by
  have hu : 0 < 1-t := by linarith [ht.2]
  rcases hp with h|h
  · rw [h] at hm ⊢
    by_contra hn
    have hap : 0 < a := lt_of_le_of_ne ha.1 (Ne.symm hn)
    nlinarith [mul_pos hu hap,mul_nonneg ht.1.le hb.1]
  · rw [h] at hm ⊢
    by_contra hn
    have hap : 0 < s-a := sub_pos.mpr (lt_of_le_of_ne ha.2 hn)
    nlinarith [mul_pos hu hap,mul_nonneg ht.1.le (sub_nonneg.mpr hb.2)]

theorem square_extreme (s : ℝ) (p : Plane)
    (hx : p.1 = 0 ∨ p.1 = s) (hy : p.2 = 0 ∨ p.2 = s) :
    StrictExtreme (ProblemStatement.square s) p := by
  intro a ha b hb t ht0 ht1 hm
  change 0 ≤ a.1 ∧ a.1 ≤ s ∧ 0 ≤ a.2 ∧ a.2 ≤ s at ha
  change 0 ≤ b.1 ∧ b.1 ≤ s ∧ 0 ≤ b.2 ∧ b.2 ≤ s at hb
  apply Prod.ext
  · exact scalar_extreme s a.1 b.1 p.1 t ⟨ha.1,ha.2.1⟩ ⟨hb.1,hb.2.1⟩ hx
      ⟨ht0,ht1⟩ (congrArg Prod.fst hm)
  · exact scalar_extreme s a.2 b.2 p.2 t ha.2.2 hb.2.2 hy
      ⟨ht0,ht1⟩ (congrArg Prod.snd hm)

variable {I : Type*} [Fintype I] {n : I → ℕ} {v : ∀ i, Fin (n i) → Plane}
  {s : ∀ i, Fin (n i) → Finset ℝ} {Q : I → Set Plane}

variable (D : Data n v s Q)

/-- Use true target corners and branching vertices only. In particular,
do not retain arbitrary flat vertices of the chosen boundary witness. -/
def keep (corners : Finset Plane) (p : Plane) : Prop :=
  p ∈ corners ∨ 3 ≤ degree D p

theorem keep_degree_two (corners : Finset Plane) (d : Occurrence n s)
    (h : ¬ keep D corners (D.start d)) : degree D (D.start d) = 2 := by
  have hlo := degree_ge_two D (D.start d) d rfl
  have hhi : ¬ 3 ≤ degree D (D.start d) := fun hh => h (Or.inr hh)
  omega

/-- Any retained corner in the exact raw vertex set suffices for all
faces to have a nonempty retained interval decomposition. -/
theorem keep_hits (corners V : Finset Plane)
    (hn : ∀ i, 3 ≤ n i)
    (hb : ∀ i, frontier (Q i) = ⋃ k, ProblemStatement.edge (v i) k)
    (hex : ∀ i k t, t ∈ s i k ↔ 0 ≤ t ∧ t ≤ 1 ∧
      edgePoint (v i k) (v i (ProblemStatement.next k)) t ∈ V)
    (hvmem : ∀ i k, v i k ∈ V)
    (hrange : Set.range D.start = (V : Set Plane))
    (hreach : ∀ a b, Relation.ReflTransGen
      (fun p q : Plane => ∃ d, D.start d = p ∧ D.finish d = q)
      (D.start a) (D.start b))
    (hc : ∃ p ∈ corners, p ∈ V) :
    ∀ i, ∃ b : FaceCell (s i), keep D corners (D.start ⟨i,b⟩) := by
  obtain ⟨p,hpc,hpv⟩ := hc
  have hmem : p ∈ Set.range D.start := by rw [hrange]; exact hpv
  obtain ⟨r,hr⟩ := hmem
  have hkeep : keep D corners (D.start r) := Or.inl (by rwa [hr])
  intro i
  obtain ⟨a⟩ := face_nonempty D V hn hb hex hvmem i
  exact every_face_hits D (keep D corners) (keep_degree_two D corners) hreach r hkeep i a

end

end PolygonDissection.CellKernelMarking
end

section
-- Source: PolygonDissection/CellBoundaryChain.lean
-- import hoisted: import PolygonDissection.CellKernelIntervals
-- import hoisted: import PolygonDissection.CellKernelMarking
-- import hoisted: import PolygonDissection.LeafRigidCorners
-- import hoisted: import Mathlib.Data.ZMod.Basic
-- import hoisted: import Mathlib.Tactic.Abel

/-! Mod-two coarse boundary cancellation on the existing actual
retained intervals. Independent of selected true-start enumeration,
finite source tables, leaf partners, and exact overlap. Unbuilt. -/
namespace PolygonDissection.CellBoundaryChain
open AffineSectorTransport GeometricSubdivision
open CellOwnerWitness CellFaceOrder DirectedCells CellIncidence
open CellKernelCount CellKernelIntervals
open scoped BigOperators
noncomputable section
open scoped Classical

variable {A : Type*} [Fintype A]
  {n : Option A → ℕ} {v : ∀ i, Fin (n i) → Plane}
  {s : ∀ i, Fin (n i) → Finset ℝ} {Q : Option A → Set Plane}
variable (D : Data n v s Q) (K : Plane → Prop)
variable (hhit : ∀ i, ∃ b : FaceCell (s i), K (D.start ⟨i,b⟩))
variable (hdeg : ∀ d, ¬ K (D.start d) → degree D (D.start d)=2)

include hdeg in
/-- The endpoint of a retained interval is the start of its actual
reverse. The reverse's endpoint is the original start. This uses
the already established first-return reversal, not a chord. -/
theorem reverse_endpoints (a : Retained D K) :
    D.start (kernelTwin D K hhit a).val =
      D.finish (intervalLast D K hhit a.val) ∧
    D.finish (intervalLast D K hhit (kernelTwin D K hhit a).val) =
      D.start a.val := by
  have h (x : Retained D K) :
      D.start (kernelTwin D K hhit x).val =
        D.finish (intervalLast D K hhit x.val) :=
    (D.twin_reverse (intervalLast D K hhit x.val)).1
  refine ⟨h a,?_⟩
  rw [← h, kernelTwin_involutive D K hhit hdeg a]

variable {X : Type*} (key : Plane → X) (w : X → X → ZMod 2)
variable (hw : ∀ x y, w x y=w y x)

def intervalWeight (a : Retained D K) : ZMod 2 :=
  w (key (D.start a.val)) (key (D.finish (intervalLast D K hhit a.val)))

include hdeg hw in
theorem reverse_weight (a : Retained D K) :
    intervalWeight D K hhit key w (kernelTwin D K hhit a) =
      intervalWeight D K hhit key w a := by
  obtain ⟨h1,h2⟩ := reverse_endpoints D K hhit hdeg a
  unfold intervalWeight
  rw [h1,h2,hw]

include hdeg hw in
/-- All retained intervals cancel in pairs, INCLUDING repeated
endpoint keys. Restricting to real owners leaves exactly the
exterior chain. The real owner on the reverse is not selected
or enumerated by a true-start map. -/
theorem real_eq_exterior [Fintype (Retained D K)] :
    (∑ a : Retained D K, if a.val.1=none then 0 else
      intervalWeight D K hhit key w a) =
    (∑ a : Retained D K, if a.val.1=none then
      intervalWeight D K hhit key w a else 0) := by
  classical
  let W := intervalWeight D K hhit key w
  have hzero (x : ZMod 2) : x+x=0 := by
    have ht : (2 : ZMod 2) = 0 := by decide
    rw [← two_mul, ht, zero_mul]
  have hall : (∑ a : Retained D K, W a)=0 := by
    apply Finset.sum_involution (fun a _ => kernelTwin D K hhit a)
    · intro a _
      rw [show W (kernelTwin D K hhit a)=W a from reverse_weight D K hhit hdeg key w hw a]
      exact hzero _
    · intro a _ _
      intro h
      exact kernelTwin_other D K hhit a (congrArg (fun x : Retained D K => x.val.1) h)
    · intro a _
      exact Finset.mem_univ _
    · intro a _
      exact kernelTwin_involutive D K hhit hdeg a
  have hsplit :
      (∑ a : Retained D K, if a.val.1=none then 0 else W a) +
      (∑ a : Retained D K, if a.val.1=none then W a else 0)=0 := by
    rw [← Finset.sum_add_distrib]
    convert hall using 1
    apply Finset.sum_congr rfl
    intro a _
    split_ifs <;> simp
  change (∑ a : Retained D K, if a.val.1=none then 0 else W a) =
    (∑ a : Retained D K, if a.val.1=none then W a else 0)
  let x := ∑ a, if a.val.1=none then 0 else W a
  let y := ∑ a, if a.val.1=none then W a else 0
  change x = y
  have hxy : x+y=0 := hsplit
  calc
    x = x+(y+y) := by rw [hzero y, add_zero]
    _ = (x+y)+y := (add_assoc x y y).symm
    _ = y := by rw [hxy, zero_add]



section Augmented
open CellKernelMarking LeafRigidCorners

/-- Extend the already used geometric retained predicate by actual
real true corners. There is no new enumeration or numbering. -/
def augmented (corners : Finset Plane) (p : Plane) : Prop :=
  keep D corners p ∨ ∃ d : Occurrence n s, D.start d=p ∧
    d.1≠none ∧ trueCorner (Q d.1) p

theorem augmented_degree_two (corners : Finset Plane) (d : Occurrence n s)
    (h : ¬ augmented D corners (D.start d)) :
    degree D (D.start d)=2 :=
  keep_degree_two D corners d (fun h' => h (Or.inl h'))

theorem augmented_hits (corners : Finset Plane)
    (h : ∀ i, ∃ b : FaceCell (s i), keep D corners (D.start ⟨i,b⟩)) :
    ∀ i, ∃ b : FaceCell (s i), augmented D corners (D.start ⟨i,b⟩) := by
  intro i
  obtain ⟨b,hb⟩ := h i
  exact ⟨b,Or.inl hb⟩

theorem augmented_true (corners : Finset Plane) (d : Occurrence n s)
    (hr : d.1≠none) (ht : trueCorner (Q d.1) (D.start d)) :
    augmented D corners (D.start d) :=
  Or.inr ⟨d,rfl,hr,ht⟩

end Augmented

section Corrections
variable {X' : Type*} (W : X' → X' → ZMod 2)

theorem double_zero (x : ZMod 2) : x+x=0 := by
  have ht : (2 : ZMod 2) = 0 := by decide
  rw [← two_mul, ht, zero_mul]

def correction (a b c : X') : ZMod 2 := W a b+W b c+W a c

/-- One removal is a local three-point correction. The other side
of a straight run has the middle stop; count both sides. -/
theorem one_flat (a b c : X') :
    W a c+(W a b+W b c)=correction W a b c := by
  unfold correction
  abel

/-- Two flat points on the same side: after deleting b, the
neighbors of c are a and d. The canceled diagonal is a,c. -/
theorem two_flats_same (a b c d : X') :
    W a d+(W a b+W b c+W c d)=
      correction W a b c+correction W a c d := by
  unfold correction
  calc
    _ = W a d+(W a b+W b c+W c d)+(W a c+W a c) := by
      rw [double_zero,add_zero]
    _ = _ := by abel

/-- On opposite sides the two individual corrections retain their
original neighbors. The common middle interval cancels. -/
theorem two_flats_opposite (a b c d : X') :
    (W a c+W c d)+(W a b+W b d)=
      correction W a b c+correction W b c d := by
  unfold correction
  calc
    _ = (W a c+W c d)+(W a b+W b d)+(W b c+W b c) := by
      rw [double_zero,add_zero]
    _ = _ := by abel

end Corrections


section PermutationCorrection
variable {H X' : Type*} [Fintype H]
    (next : Equiv.Perm H) (point finish : H → X')
    (stop : H → Bool) (W : X' → X' → ZMod 2)

/-- Face order need not be enumerated. At a retained dart, finish is
the first owner-true stop strictly ahead (or next exterior stop).
The two local laws are enough for the total correction.
This uses the actual face successor permutation, not a leaf matching. -/
theorem correction_by_successor
    (hstop : ∀ a, stop (next a)=true → finish a=point (next a))
    (hflat : ∀ a, stop (next a)=false → finish a=finish (next a)) :
    (∑ a, if stop a then W (point a) (finish a) else 0) =
      (∑ a, W (point a) (point (next a))) +
      (∑ a, if stop (next a) then 0 else
        correction W (point a) (point (next a)) (finish (next a))) := by
  classical
  let G : H → ZMod 2 := fun a => W (point a) (finish a)
  let A : H → ZMod 2 := fun a => W (point a) (point (next a))
  let B : H → ZMod 2 := fun a => if stop a then G a else 0
  let F : H → ZMod 2 := fun a => if stop a then 0 else G a
  let C : H → ZMod 2 := fun a => if stop (next a) then 0 else
    correction W (point a) (point (next a)) (finish (next a))
  have hloc (a : H) : A a+C a=G a+F (next a) := by
    cases hs : stop (next a)
    · have he := hflat a hs
      simp only [A,C,G,F,hs,Bool.false_eq_true,if_false,correction,he]
      calc
        _ = (W (point a) (point (next a))+W (point a) (point (next a)))+
          (W (point (next a)) (finish (next a))+W (point a) (finish (next a))) := by abel
        _ = _ := by rw [double_zero,zero_add]; abel
    · simp only [A,C,G,F,hs,if_true,hstop a hs,add_zero]
  have hsplit (a : H) : G a=B a+F a := by
    cases hs : stop a <;> simp [B,F,hs]
  have hsum : (∑ a, A a)+(∑ a, C a)=(∑ a, G a)+(∑ a, F (next a)) := by
    rw [← Finset.sum_add_distrib,← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun a _ => hloc a)
  rw [Equiv.sum_comp next F] at hsum
  have hg : (∑ a, G a)=(∑ a, B a)+(∑ a, F a) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun a _ => hsplit a)
  rw [hg,add_assoc,double_zero,add_zero] at hsum
  exact hsum.symm


/-- With at most two flat retained occurrences per placement the
next true stop is at distance at most three in the face permutation.
No enumeration of a full true or retained cycle is needed. -/
def shortFinish (a : H) : X' :=
  if stop (next a) then point (next a)
  else if stop (next (next a)) then point (next (next a))
  else point (next (next (next a)))

theorem shortFinish_stop (a : H) (h : stop (next a)=true) :
    shortFinish next point stop a=point (next a) := by
  simp [shortFinish,h]

theorem shortFinish_flat
    (hthree : ∀ a, stop (next a)=false → stop (next (next a))=false →
      stop (next (next (next a)))=true)
    (a : H) (h : stop (next a)=false) :
    shortFinish next point stop a=shortFinish next point stop (next a) := by
  cases h' : stop (next (next a))
  · simp [shortFinish,h,h',hthree a h h']
  · simp [shortFinish,h,h']

theorem shortFinish_correction
    (hthree : ∀ a, stop (next a)=false → stop (next (next a))=false →
      stop (next (next (next a)))=true) :
    (∑ a, if stop a then W (point a) (shortFinish next point stop a) else 0) =
      (∑ a, W (point a) (point (next a))) +
      (∑ a, if stop (next a) then 0 else
        correction W (point a) (point (next a))
          (shortFinish next point stop (next a))) :=
  correction_by_successor next point (shortFinish next point stop) stop W
    (shortFinish_stop next point stop)
    (shortFinish_flat next point stop hthree)


/-- Index the correction by the flat retained occurrence itself.
There is one term for each F passing owner, not one term per
selected true edge. The predecessor is the actual incoming
retained interval, and the far endpoint is the next true stop. -/
theorem correction_at_flat
    (hthree : ∀ a, stop (next a)=false → stop (next (next a))=false →
      stop (next (next (next a)))=true) :
    (∑ a, if stop a then W (point a) (shortFinish next point stop a) else 0) =
      (∑ a, W (point a) (point (next a))) +
      (∑ a, if stop a then 0 else correction W (point (next.symm a))
        (point a) (shortFinish next point stop a)) := by
  let C : H → ZMod 2 := fun a => if stop a then 0 else
    correction W (point (next.symm a)) (point a) (shortFinish next point stop a)
  have h : (∑ a, if stop (next a) then 0 else
      correction W (point a) (point (next a))
        (shortFinish next point stop (next a))) = ∑ a, C a := by
    calc
      _ = ∑ a, C (next a) := by
        apply Finset.sum_congr rfl
        intro a _
        simp only [C,Equiv.symm_apply_apply]
      _ = _ := Equiv.sum_comp next C
  rw [shortFinish_correction next point stop W hthree,h]

end PermutationCorrection

end
end PolygonDissection.CellBoundaryChain

#print axioms PolygonDissection.CellBoundaryChain.real_eq_exterior
#print axioms PolygonDissection.CellBoundaryChain.correction_at_flat
end

section
-- Source: PolygonDissection/CellKernelFaces.lean
-- import hoisted: import PolygonDissection.CellKernelConnectivity

/-! Face orbits of the suppressed kernel, via the raw block projection.
Draft pending target build and audit. -/
namespace PolygonDissection.CellKernelFaces
open CellOwnerWitness CellFaceOrder DirectedCells CellIncidence CellEdgeGraph
open CellKernelCount CellKernelRetained CellKernelIntervals CellKernelConnectivity
open AffineSectorTransport GeometricSubdivision LocalPolygonGeometry
noncomputable section

variable {I : Type*} [Fintype I] {n : I → ℕ} {v : ∀ i, Fin (n i) → Plane}
  {s : ∀ i, Fin (n i) → Finset ℝ} {Q : I → Set Plane}
variable (D : Data n v s Q) (R : Plane → Prop)
  (hhit : ∀ i, ∃ b : FaceCell (s i), R (D.start ⟨i,b⟩))
  (hdeg : ∀ d, ¬ R (D.start d) → degree D (D.start d) = 2)

def project (d : Occurrence n s) : Retained D R :=
  ⟨blockStart D R hhit d,blockStart_retained D R hhit d⟩

def next (a : Retained D R) : Retained D R :=
  kernelRho D R (kernelTwin D R hhit a)

include hdeg in
theorem project_retained (a : Retained D R) :
    project D R hhit a.val = a := by
  apply Subtype.ext
  exact block_at_retained D R hhit hdeg _ a.property

include hdeg in
theorem project_owner (d : Occurrence n s) :
    (project D R hhit d).val.1 = d.1 :=
  run_owner D R (blockStart_prefix D R hhit hdeg d)

theorem next_owner (a : Retained D R) :
    (next D R hhit a).val.1 = a.val.1 := by
  change (kernelRho D R (kernelTwin D R hhit a)).val.1 = a.val.1
  rw [kernel_successor]
  exact (run_owner D R (interval_spec D R hhit a.val).1).symm

include hdeg in
theorem next_bijective : Function.Bijective (next D R hhit) :=
  (kernelRho D R).bijective.comp (kernelTwin_involutive D R hhit hdeg).bijective

include hdeg in
theorem project_step (d : Occurrence n s) :
    project D R hhit (D.phi d) = project D R hhit d ∨
      project D R hhit (D.phi d) = next D R hhit (project D R hhit d) := by
  by_cases h : R (D.finish d)
  · right
    have hr : R (D.start (D.phi d)) := by rwa [D.phi_endpoint]
    have he := interval_unique D R (blockStart_prefix D R hhit hdeg d) h
      (interval_spec D R hhit (blockStart D R hhit d)).1
      (interval_spec D R hhit (blockStart D R hhit d)).2
    apply Subtype.ext
    change blockStart D R hhit (D.phi d) =
      (kernelRho D R (kernelTwin D R hhit (project D R hhit d))).val
    rw [block_at_retained D R hhit hdeg _ hr,kernel_successor]
    change D.phi d = D.phi (intervalLast D R hhit (blockStart D R hhit d))
    rw [← he.1]
  · left
    apply Subtype.ext
    exact block_at_removed_finish D R hhit hdeg d h

include hdeg in
theorem project_iterate (d : Occurrence n s) (m : ℕ) :
    ∃ k, ((next D R hhit)^[k]) (project D R hhit d) =
      project D R hhit (((D.phi : Occurrence n s → Occurrence n s)^[m]) d) := by
  induction m with
  | zero => exact ⟨0,rfl⟩
  | succ m ih =>
    obtain ⟨k,hk⟩ := ih
    rw [Function.iterate_succ_apply']
    rcases project_step D R hhit hdeg
      (((D.phi : Occurrence n s → Occurrence n s)^[m]) d) with h|h
    · exact ⟨k,hk.trans h.symm⟩
    · exact ⟨k+1,by rw [Function.iterate_succ_apply',hk,← h]⟩

include hdeg in
/-- The suppressed face orbits are precisely the original owner labels.
In particular no extra cycles can be created by suppression. -/
theorem reaches_iff_owner (a b : Retained D R) :
    (∃ k, ((next D R hhit)^[k]) a = b) ↔ a.val.1 = b.val.1 := by
  constructor
  · rintro ⟨k,hk⟩
    have hi (m : ℕ) : (((next D R hhit)^[m]) a).val.1 = a.val.1 := by
      induction m with
      | zero => rfl
      | succ m ih => rw [Function.iterate_succ_apply',next_owner,ih]
    exact (hi k).symm.trans (congrArg (fun x : Retained D R => x.val.1) hk)
  · intro h
    have hr : ∃ m, ((D.phi : Occurrence n s → Occurrence n s)^[m]) a.val = b.val := by
      rcases a with ⟨⟨i,x⟩,ha⟩
      rcases b with ⟨⟨j,y⟩,hb⟩
      change i = j at h
      subst j
      obtain ⟨m,hm⟩ := D.reaches i x y
      exact ⟨m,by rw [phi_iterate,hm]⟩
    obtain ⟨m,hm⟩ := hr
    obtain ⟨k,hk⟩ := project_iterate D R hhit hdeg a.val m
    rw [hm,project_retained D R hhit hdeg a,project_retained D R hhit hdeg b] at hk
    exact ⟨k,hk⟩

theorem face_vertex_injective (a b : Retained D R)
    (ho : a.val.1 = b.val.1) (hs : D.start a.val = D.start b.val) : a = b :=
  Subtype.ext (same_start_owner D _ _ hs ho)

include hhit in
/-- A retained-face representative exists for every actual owner. -/
theorem owner_surjective :
    Function.Surjective (fun a : Retained D R => a.val.1) := by
  intro i
  obtain ⟨b,hb⟩ := hhit i
  exact ⟨⟨⟨i,b⟩,hb⟩,rfl⟩

end
end PolygonDissection.CellKernelFaces
end

section
-- Source: PolygonDissection/CellKernelNumbering.lean
-- import hoisted: import PolygonDissection.CellKernelMarking

/-! Count and number actual retained internal darts. No finite-table
membership or geometric realizability is assumed. Unbuilt draft. -/
open Set
open scoped BigOperators
namespace PolygonDissection.CellKernelNumbering
open AffineSectorTransport GeometricSubdivision LocalPolygonGeometry
open CellOwnerWitness CellFaceOrder DirectedCells CellIncidence
open CellKernelCount CellKernelPorts CellKernelMarking CellKernelIntervals
noncomputable section
local instance (p : Prop) : Decidable p := Classical.propDecidable p

variable {A : Type*} [Fintype A]
  {n : Option A → ℕ} {v : ∀ i, Fin (n i) → Plane}
  {s : ∀ i, Fin (n i) → Finset ℝ} {Q : Option A → Set Plane}
variable (D : Data n v s Q)
local instance : Fintype (Occurrence n s) := Fintype.ofFinite _

abbrev InternalPort (corners : Finset Plane) :=
  {d : Occurrence n s // keep D corners (D.start d) ∧ d.1 ≠ none ∧ (D.twin d).1 ≠ none}

local instance (corners : Finset Plane) : Fintype (InternalPort D corners) :=
  Fintype.ofFinite _

theorem internal_at_interior (d : Occurrence n s)
    (h : ¬ onExterior D (D.start d)) :
    d.1 ≠ none ∧ (D.twin d).1 ≠ none := by
  constructor
  · intro he
    exact h ⟨d,rfl,he⟩
  · intro he
    exact h ⟨D.rho d,D.rho_start d,he⟩

theorem ports_eq_degree_of_interior (p : Plane)
    (hp : ¬ onExterior D p) : ports D p = degree D p := by
  classical
  unfold ports degree
  apply Finset.sum_congr rfl
  intro d _
  by_cases h : D.start d = p
  · have hi := internal_at_interior D d (by rwa [h])
    simp [h,hi.1,hi.2]
  · simp [h]

theorem port_card (corners V : Finset Plane)
    (hends : ∀ d, D.start d ∈ V) :
    Fintype.card (InternalPort D corners) =
      ∑ p : ↥V, if keep D corners p.val then ports D p.val else 0 := by
  classical
  let T : Finset (Occurrence n s) := Finset.univ.filter
    (fun d => keep D corners (D.start d) ∧ d.1 ≠ none ∧ (D.twin d).1 ≠ none)
  let e : ↥T ≃ InternalPort D corners :=
    { toFun := fun d => ⟨d.val,(Finset.mem_filter.mp d.property).2⟩
      invFun := fun d => ⟨d.val,Finset.mem_filter.mpr ⟨Finset.mem_univ _,d.property⟩⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hT : T.card = ∑ d : Occurrence n s,
      if keep D corners (D.start d) ∧ d.1 ≠ none ∧ (D.twin d).1 ≠ none then (1 : ℕ) else 0 := by
    rw [← Finset.sum_filter]
    simp [T]
  rw [← Fintype.card_congr e,Fintype.card_coe,hT]
  symm
  unfold ports
  have hmove (p : ↥V) :
      (if keep D corners p.val then
        (∑ d : Occurrence n s, if D.start d = p.val ∧ d.1 ≠ none ∧
          (D.twin d).1 ≠ none then (1 : ℕ) else 0) else 0) =
      ∑ d : Occurrence n s, if keep D corners p.val ∧ D.start d = p.val ∧
        d.1 ≠ none ∧ (D.twin d).1 ≠ none then 1 else 0 := by
    by_cases h : keep D corners p.val <;> simp [h]
  simp_rw [hmove]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro d _
  let p₀ : ↥V := ⟨D.start d,hends d⟩
  rw [Finset.sum_eq_single p₀]
  · simp [p₀]
  · intro b _ hb
    have hne : D.start d ≠ b.val := fun h => hb (Subtype.ext h.symm)
    simp [hne]
  · simp

/-- Exactly b+3q ports remain: exterior ports are all retained, and
each retained interior vertex has degree three. Flat target witnesses
do not contribute a port. -/
theorem port_card_eq (corners V : Finset Plane)
    (hends : ∀ d, D.start d ∈ V)
    (hrange : Set.range D.start = (V : Set Plane))
    (hc : ∀ p ∈ corners, onExterior D p)
    (hthree : Fintype.card A = 3) :
    Fintype.card (InternalPort D corners) = bCount D V + 3*qCount D V := by
  classical
  rw [port_card D corners V hends]
  have h (p : ↥V) :
      (if keep D corners p.val then ports D p.val else 0) =
        (if onExterior D p.val then ports D p.val else 0) +
        3 * (if ¬ onExterior D p.val ∧ degree D p.val = 3 then 1 else 0) := by
    by_cases ho : onExterior D p.val
    · by_cases hk : keep D corners p.val
      · simp [ho,hk]
      · obtain ⟨d,hd,he⟩ := ho
        have hlo := degree_ge_two D p.val d hd
        have hhi : ¬ 3 ≤ degree D p.val := fun hh => hk (Or.inr hh)
        have hdeg : degree D p.val = 2 := by omega
        have hzero : ports D p.val = 0 := by rw [exterior_ports D p.val d hd he,hdeg]
        have ho' : onExterior D p.val := ⟨d,hd,he⟩
        simp [hk,ho',hzero]
    · have hnc : p.val ∉ corners := fun hp => ho (hc _ hp)
      have hdeg := degree_interior_le D p.val ho
      rw [hthree] at hdeg
      rw [ports_eq_degree_of_interior D p.val ho]
      by_cases he : degree D p.val = 3
      · simp [keep,hnc,ho,he]
      · have hn : ¬ 3 ≤ degree D p.val := by omega
        simp [keep,hnc,ho,he,hn]
  unfold bCount qCount
  rw [Finset.mul_sum,← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl (fun p _ => h p)

theorem port_card_kernel (corners V : Finset Plane)
    (hends : ∀ d, D.start d ∈ V)
    (hrange : Set.range D.start = (V : Set Plane))
    (hc : ∀ p ∈ corners, onExterior D p)
    (hthree : Fintype.card A = 3)
    (hcount : bCount D V + qCount D V = 4) :
    Fintype.card (InternalPort D corners) = 4+2*qCount D V := by
  rw [port_card_eq D corners V hends hrange hc hthree]
  omega

/-- This numbering is of the actual internal ports, not of a separately
generated abstract graph. Its order can later be permuted to the
boundary-word convention without changing the count. -/
def portNumbering (corners V : Finset Plane)
    (hends : ∀ d, D.start d ∈ V)
    (hrange : Set.range D.start = (V : Set Plane))
    (hc : ∀ p ∈ corners, onExterior D p)
    (hthree : Fintype.card A = 3)
    (hcount : bCount D V + qCount D V = 4) :
    InternalPort D corners ≃ Fin (4+2*qCount D V) :=
  Fintype.equivFinOfCardEq (port_card_kernel D corners V hends hrange hc hthree hcount)

end
end PolygonDissection.CellKernelNumbering
end
