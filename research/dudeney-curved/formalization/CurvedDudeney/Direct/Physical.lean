import CurvedDudeney.Direct.ReturnCount

/-!
Isometric parametrizations of the physical supporting lines. Equal ranges
give a translation or reflection by distances to two points. This turns
ordinary coincidences into overlap matches, and reduces finiteness of
unmatched states to finiteness of the marked physical sites.
-/

set_option autoImplicit false
noncomputable section
namespace CurvedDudeney.Direct
open Set
variable {Y A : Type} [MetricSpace Y]

/-- Two reference points determine the change of distance coordinate. -/
theorem same_line {f g : ℝ → Y}
    (df : ∀ t u, dist (f t) (f u) = |t - u|)
    (dg : ∀ t u, dist (g t) (g u) = |t - u|) (line : range f = range g) :
    ∃ m : Motion, ∀ t, g (m.eval t) = f t := by
  have lift (t : ℝ) : f t ∈ range g := by rw [← line]; exact mem_range_self t
  obtain ⟨c, hc⟩ := lift 0
  obtain ⟨d, hd⟩ := lift 1
  have distEq (t s : ℝ) (hs : g s = f t) (u v : ℝ) (hv : g v = f u) :
      s - v = t - u ∨ s - v = -(t - u) := by
    rw [← abs_eq_abs, ← dg, ← df, hs, hv]
  have sign := distEq 1 d hd 0 c hc
  have solve (t s : ℝ) (hs : g s = f t) :
      (d - c = 1 → c + t = s) ∧ (d - c = -1 → c - t = s) := by
    rcases distEq t s hs 0 c hc with a | a <;>
      rcases distEq t s hs 1 d hd with b | b <;> constructor <;> intro e <;> linarith
  rcases sign with pos | neg
  · refine ⟨⟨c, false⟩, fun t => ?_⟩
    obtain ⟨s, hs⟩ := lift t
    exact (congrArg g ((solve t s hs).1 (by linarith))).trans hs
  · refine ⟨⟨c, true⟩, fun t => ?_⟩
    obtain ⟨s, hs⟩ := lift t
    exact (congrArg g ((solve t s hs).2 (by linarith))).trans hs

/-- Each occurrence has a supporting line, with the selected interval
parametrized from zero to its intrinsic length. -/
structure Physical (A Y : Type) [MetricSpace Y] where
  length : A → ℝ
  positive : ∀ i, 0 < length i
  outer : Finset (Label A)
  line : Label A → ℝ → Y
  metric : ∀ a t u, dist (line a t) (line a u) = |t - u|

namespace Physical
variable (D : Physical A Y)

theorem injective (a : Label A) : Function.Injective (D.line a) := by
  intro t u e
  have h := D.metric a t u
  rw [e, dist_self] at h
  exact sub_eq_zero.mp (abs_eq_zero.mp h.symm)

def aligned (a b : Label A) := range (D.line a) = range (D.line b)

open Classical in
def change (a b : Label A) : Motion :=
  if h : D.aligned a b then (same_line (D.metric a) (D.metric b) h).choose else ⟨0, false⟩

theorem change_spec {a b : Label A} (h : D.aligned a b) (t : ℝ) :
    D.line b ((D.change a b).eval t) = D.line a t := by
  rw [change, dif_pos h]
  exact (same_line (D.metric a) (D.metric b) h).choose_spec t

def lines : Lines A where
  length := D.length
  positive := D.positive
  outer := D.outer
  aligned := D.aligned
  change := D.change
  identity a t := D.injective a (D.change_spec rfl t)

def site (x : D.lines.Point) : Bool × Y := (x.label.1, D.line x.label x.pos)

/-- Ordinary coincidence on the same supporting line, with placement
recorded in the site. A transverse intersection is not a seam. -/
def contact (x y : D.lines.Point) :=
  D.site x = D.site y ∧ x.label ≠ y.label ∧ D.aligned x.label y.label

theorem overlap_iff (x y : D.lines.Point) : Lines.overlap x y ↔ D.contact x y := by
  constructor
  · rintro ⟨side, ne, col, pos⟩
    refine ⟨Prod.ext side ?_, ne, col⟩
    change D.line x.label x.pos = D.line y.label y.pos
    rw [pos]
    exact (D.change_spec col x.pos).symm
  · rintro ⟨site, ne, col⟩
    refine ⟨congrArg (fun p : Bool × Y => p.1) site, ne, col, D.injective y.label ?_⟩
    exact (congrArg Prod.snd site).symm.trans (D.change_spec col x.pos).symm

/-- The geometric obligations left for physical straight carriers. Only
existence of contacts away from the marked sites is required. -/
structure Incidence (B : Finset (Bool × Y)) : Prop where
  unique : ∀ x y z, D.contact x y → D.contact x z → y = z
  exterior : ∀ x y, x.label ∈ D.outer → ¬ D.contact x y
  ordinary : ∀ x, x.label ∉ D.outer → D.site x ∉ B → ∃ y, D.contact x y

variable {D} {B : Finset (Bool × Y)} (I : D.Incidence B)
include I

theorem compatible : D.lines.Compatible where
  symmetric x y h := by
    obtain ⟨site, ne, col⟩ := (D.overlap_iff _ _).mp h
    exact (D.overlap_iff y x).mpr ⟨site.symm, Ne.symm ne, Eq.symm col⟩
  unique x y z h k := I.unique x y z ((D.overlap_iff _ _).mp h) ((D.overlap_iff _ _).mp k)
  outside x y hx h := I.exterior x y hx ((D.overlap_iff _ _).mp h)

theorem stop_marked {x : D.lines.Point} (h : x ∈ D.lines.stops) : D.site x ∈ B := by
  by_contra outside
  obtain ⟨y, contact⟩ := I.ordinary x h.2 outside
  exact h.1 ⟨y, (D.overlap_iff x y).mpr contact⟩

theorem finite_stops [Finite A] : D.lines.stops.Finite := by
  have finite := (Set.finite_univ (α := Label A)).prod B.finite_toSet
  apply finite.of_injOn (f := fun x : D.lines.Point => (x.label, D.site x))
  · exact fun _ hx => ⟨trivial, stop_marked I hx⟩
  · rintro ⟨a, t, ht⟩ hx ⟨b, u, hu⟩ hy e
    obtain ⟨rfl, site⟩ := Prod.mk.inj e
    have same : t = u := D.injective a (congrArg Prod.snd site)
    subst u
    rfl

/-- This form needs only the finite geometric incidence data. -/
theorem exterior_returns [Finite A] :
    ∃ (F : Finset (Band (Label A))) (P : (compatible I).straight.Pairing F),
      Band.Cover ((compatible I).straight.points (compatible I).matching.regular) F ∧
      2 * P.representatives.card = D.outer.card +
        ((compatible I).matching.finite_cuts
          ((compatible I).finite_through (finite_stops I))).toFinset.card ∧
      ((compatible I).matching.finite_cuts
        ((compatible I).finite_through (finite_stops I))).toFinset.card ≤
          (finite_stops I).toFinset.card :=
  (compatible I).finite_returns (finite_stops I)

end Physical
end CurvedDudeney.Direct
