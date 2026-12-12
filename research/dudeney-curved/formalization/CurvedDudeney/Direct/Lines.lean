import CurvedDudeney.Direct.Exterior
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Data.Fintype.Prod

/-!
Two placements of each selected open straight segment. Use distance from
the same intrinsic endpoint in both placements. Collinear occurrences have
a fixed coordinate change on their supporting lines. Overlap is tested at
the point itself, so a partial match need not be subdivided in advance.
-/

set_option autoImplicit false
noncomputable section
namespace CurvedDudeney.Direct

abbrev Label (A : Type) := Bool × A

structure Lines (A : Type) where
  length : A → ℝ
  positive : ∀ i, 0 < length i
  outer : Finset (Label A)
  aligned : Label A → Label A → Prop
  change : Label A → Label A → Motion
  identity : ∀ a t, (change a a).eval t = t

namespace Lines
open Set Filter Topology
variable {A : Type} (L : Lines A)

structure Point where
  label : Label A
  pos : ℝ
  interior : pos ∈ Ioo 0 (L.length label.2)

variable {L}

def swap (x : L.Point) : L.Point :=
  ⟨(!x.label.1, x.label.2), x.pos, x.interior⟩

theorem swap_swap (x : L.Point) : swap (swap x) = x := by
  simp [swap]

theorem swap_free (x : L.Point) : swap x ≠ x := by
  intro h
  have e : (!x.label.1) = x.label.1 := congrArg (fun y => y.label.1) h
  cases v : x.label.1 <;> simp [v] at e

def overlap (x y : L.Point) : Prop :=
  x.label.1 = y.label.1 ∧ x.label ≠ y.label ∧ L.aligned x.label y.label ∧
    y.pos = (L.change x.label y.label).eval x.pos

/-- These are pointwise statements about the two physical seam diagrams.
No continuity, finite return, or matching of endpoints is part of them. -/
structure Compatible (L : Lines A) : Prop where
  symmetric : ∀ x y : L.Point, overlap x y → overlap y x
  unique : ∀ x y z : L.Point, overlap x y → overlap x z → y = z
  outside : ∀ x y : L.Point, x.label ∈ L.outer → ¬ overlap x y

open Classical in
def switch (x : L.Point) := if h : ∃ y, overlap x y then h.choose else x

theorem switch_fixed (x : L.Point) : switch x = x ↔ ¬ ∃ y, overlap x y := by
  unfold switch
  split
  · rename_i h
    exact iff_of_false (fun e => h.choose_spec.2.1 (congrArg Point.label e.symm))
      (fun hn => hn h)
  · exact iff_of_true rfl (by assumption)

theorem switch_overlap {x : L.Point} (h : switch x ≠ x) : overlap x (switch x) := by
  have e := not_not.mp (mt (switch_fixed x).mpr h)
  rw [switch, dif_pos e]
  exact e.choose_spec

theorem switch_pos (x : L.Point) :
    (switch x).pos = (L.change x.label (switch x).label).eval x.pos := by
  by_cases e : switch x = x
  · rw [e, L.identity]
  · exact (switch_overlap e).2.2.2

namespace Compatible
variable (H : L.Compatible)
include H

theorem of_overlap {x y : L.Point} (h : overlap x y) : switch x = y := by
  have e : ∃ z, overlap x z := ⟨y, h⟩
  rw [switch, dif_pos e]
  exact H.unique x _ _ e.choose_spec h

theorem twice (x : L.Point) : switch (switch x) = x := by
  by_cases e : switch x = x
  · rw [e, e]
  · exact H.of_overlap (H.symmetric _ _ (switch_overlap e))

theorem fixed_outer (x : L.Point) (h : x.label ∈ L.outer) : switch x = x :=
  (switch_fixed x).mpr fun ⟨y, e⟩ => H.outside x y h e

/-- Ordinary matches persist on a neighborhood: the matched coordinate is
strictly between the two endpoints of the partner. -/
theorem nearby (x : L.Point) (h : switch x ≠ x) :
    ∀ᶠ t in 𝓝 x.pos, ∀ y : L.Point, y.label = x.label → y.pos = t →
      (switch y).label = (switch x).label := by
  obtain ⟨side, ne, col, eq⟩ := switch_overlap h
  have inside := (switch x).interior
  rw [eq] at inside
  have cont := (L.change x.label (switch x).label).continuous
  refine ((cont.tendsto x.pos).eventually (isOpen_Ioo.mem_nhds inside)).mono ?_
  intro t ht y a b
  let z : L.Point := ⟨(switch x).label, (L.change x.label (switch x).label).eval t, ht⟩
  have link : overlap y z := by
    unfold overlap
    rw [a, b]
    exact ⟨side, ne, col, rfl⟩
  rw [H.of_overlap link]

def matching : Matching L.Point where
  C := swap
  I := switch
  exterior x := x.label ∈ L.outer
  congruence := swap_swap
  free := swap_free
  switch := H.twice
  stop := H.fixed_outer

omit H in
theorem swap_label {x y : L.Point} (h : y.label = x.label) :
    (swap y).label = (swap x).label := by simp only [swap, h]

theorem localLabel (x : L.Point) (safe : ¬ H.matching.through (H.matching.step x)) :
    ∀ᶠ t in 𝓝 x.pos, ∀ y : L.Point, y.label = x.label → y.pos = t →
      (switch (swap y)).label = (switch (swap x)).label := by
  by_cases h : switch (swap x) = swap x
  · have outer : (swap x).label ∈ L.outer := by
      by_contra bad
      apply safe
      change switch (switch (swap x)) = switch (swap x) ∧
        (switch (swap x)).label ∉ L.outer
      rw [h]
      exact ⟨h, bad⟩
    refine Eventually.of_forall fun _ y e _ => ?_
    have same := swap_label e
    rw [H.fixed_outer _ (same.symm ▸ outer), h, same]
  · exact (H.nearby _ h).mono fun _ ht y e z => ht (swap y) (swap_label e) z

def straight [Finite A] : Straight H.matching (Label A) where
  carrier := Point.label
  pos := Point.pos
  unique := by
    rintro ⟨a, s, ha⟩ ⟨b, t, hb⟩ rfl rfl
    rfl
  bounded := by
    obtain ⟨u, hu⟩ := (Set.finite_range L.length).bddAbove
    exact ⟨0, u, fun x => ⟨x.interior.1.le, x.interior.2.le.trans (hu (mem_range_self _))⟩⟩
  move x := L.change (swap x).label (switch (swap x)).label
  step_pos x := switch_pos (swap x)
  localRule := by
    intro x safe
    refine (H.localLabel x safe).mono fun t ht y a b => ?_
    dsimp only [Matching.step, matching]
    rw [ht y a b, swap_label a]

end Compatible
end Lines
end CurvedDudeney.Direct
