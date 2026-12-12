import CurvedDudeney.Direct.ExteriorSize
import CurvedDudeney.Direct.Regions
import CurvedDudeney.Direct.Cells

/-!
For the finer disk alternatives, index the complementary components by
a finite type. Physical sites are assigned to components, so duplicate
rows are allowed. Only labels on the retained part matter.
-/

set_option autoImplicit false
noncomputable section
namespace CurvedDudeney.Direct.Carrier
open Set Beta DiskCount
open scoped Classical
variable {D : Three} {I : Incidence D} {F : Skeleton I}

/-- Remaining component data. The Euler formula, the cut bound, and the
global counts of branches and cuts are conclusions below. -/
structure Components (J : IncidenceGeometry I) (S : SkeletonCertificate F)
    (A : Type) [Fintype A] where
  locate : Bool × Plane → A
  row : A → Row
  retained : ∀ i, Retains J S {z | locate z = i}
  branches : ∀ i, (row i).b = (branchesIn J {z | locate z = i}).card
  cuts : ∀ i, (row i).k = (cutsIn J S {z | locate z = i}).card
  triangle : ∑ i, (row i).t = 3
  square : ∑ i, (row i).s = 4
  split_le : ∀ i, (row i).split ≤ (row i).s
  cells : ∀ i, Cells (row i)
  angle : ∀ i, (row i).rank = 0 →
    (2*((row i).t : ℤ) - 3*((row i).s : ℤ) + 6*(((row i).ft : ℤ) - ((row i).fs : ℤ))) % 12 = 0

namespace Components
variable {J : IncidenceGeometry I} {S : SkeletonCertificate F} {A : Type} [Fintype A]
  (C : Components J S A)

def rows := Finset.univ.toList.map C.row

theorem sum_rows (f : Row → ℕ) : total C.rows f = ∑ i, f (C.row i) := by
  unfold total rows
  rw [List.map_map, ← List.sum_toFinset _ (Finset.nodup_toList _), Finset.toList_toFinset]
  rfl

theorem sum_branches : total C.rows Row.b = (branchSites J).card := by
  rw [C.sum_rows]
  simp only [C.branches, branchesIn, Set.mem_setOf_eq]
  rw [Finset.sum_card_fiberwise_eq_card_filter _ _ C.locate]
  simp

theorem sum_cuts : total C.rows Row.k = (Carrier.cuts J S).card := by
  rw [C.sum_rows]
  simp only [C.cuts, cutsIn, Set.mem_setOf_eq]
  rw [Finset.sum_card_fiberwise_eq_card_filter _ _ (fun x => C.locate ((layout F).site x))]
  simp

theorem localRow (i : A) : Local (C.row i) where
  split_le := C.split_le i
  cuts_le := by rw [C.cuts, C.branches]; exact region_bound J S (C.retained i)
  euler := (C.cells i).euler
  angle := C.angle i

theorem profile (h : PolygonCounts J F (total C.rows Row.split)) :
    Profile C.rows (J.junctions .source).card (J.junctions .target).card where
  localRows p hp := by
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hp
    exact C.localRow i
  triangle := (C.sum_rows _).trans C.triangle
  square := (C.sum_rows _).trans C.square
  splitLimit := h.limit
  source := h.source
  target := h.target
  opposite := h.opposite
  branches := by rw [C.sum_branches, branch_budget]

/-- Counts for the actual return pairing, ready for DiskCount.alternatives. -/
theorem counts (h : PolygonCounts J F (total C.rows Row.split)) :
    ∃ (G : Finset (Band (Occ F))) (P : (system J S).straight.Pairing G),
      Band.Cover ((system J S).straight.points (system J S).matching.regular) G ∧
      Counts C.rows P.representatives.card (J.junctions .source).card
        (J.junctions .target).card (G.filter fun g => g.label.1 = false).card
        (G.filter fun g => ¬ g.label.1 = false).card :=
  (system J S).straight.disk_counts (system J S).starting
    ((system J S).finite_through (Physical.finite_stops (incidence J S)))
    (fun a => a.1 = false) (C.profile h) h.triangle h.square C.sum_cuts.symm

end Components
end CurvedDudeney.Direct.Carrier
