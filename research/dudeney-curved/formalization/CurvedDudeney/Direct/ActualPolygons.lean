import CurvedDudeney.Direct.PhysicalRows
import CurvedDudeney.Alpha.EnumerationFree
import CurvedDudeney.Eta.EnumerationFree.Terminal
import CurvedDudeney.Beta.ActualResidual

/-!
Instantiate the exterior size theorem from the existing geometric results.
The only input of returns_of_incidence is the incidence geometry.
-/

set_option autoImplicit false
noncomputable section
namespace CurvedDudeney.Direct.Carrier
open Set Beta
variable {D : Three} {I : Incidence D} {F : Skeleton I}

theorem exteriorFacts (D : Three) : ExteriorFacts D where
  owner connected boundary free := by
    obtain ⟨i, hi⟩ := Alpha.outer_arc_one_owner connected boundary free
    exact ⟨i, fun z hz => (mem_actualOwners _ _ _ _).mp
      ((Alpha.actualOwners_at_outer (boundary hz) i).mpr (hi hz))⟩
  straight := Alpha.exteriorStraight_of_nonjunction

theorem actual_counts (J : IncidenceGeometry I) (S : SkeletonCertificate F) :
    PolygonCounts J F (splitTips J .target).card := by
  apply counts_of_sides (exteriorFacts D) J S
    (triangleSides Eta.triangle_edge_frontier) (squareSides Eta.square_edge_frontier)
    (Eta.source_junctions_ge_three J) (Eta.target_junctions_ge_two J)
  · intro z hz hc
    have hj := (J.junctionExact _ _).mp hz
    have tip : ∃ i, z = Alpha.triangleCorner i := by
      rcases hc with ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩
      · exact ⟨0, plane_eq a b⟩
      · exact ⟨1, plane_eq a b⟩
      · exact ⟨2, plane_eq a b⟩
    obtain ⟨i, rfl⟩ := tip
    exact Alpha.triangleCorner_not_junction D i hj
  · intro two z hz
    obtain ⟨x, y, _, eq, nx, ny, _⟩ := Eta.squareTwoJunctionsOpposite D I J two
    have mem : z ∈ ({x, y} : Set Plane) := eq.le hz
    rcases mem with rfl | h
    · exact nx
    · exact (show z = y from h).symm ▸ ny
  · intro i p q hp hq
    have inside (z : Plane) (hz : i ∈ actualOwners D .target z) : z ∈ D.placed .target i :=
      (Alpha.placedClosed D .target i).closure_eq.le
        (frontier_subset_closure ((mem_actualOwners _ _ _ _).mp hz))
    exact Eta.noOppositeSquareCorners D i p q (inside p hp) (inside q hq)

/-- All original exterior counts and the selected skeleton are supplied
by the certified geometry, with no hypotheses about complementary disks. -/
theorem returns_of_incidence (J : IncidenceGeometry I) :
    ∃ (F : Skeleton I) (S : SkeletonCertificate F)
      (G : Finset (Band (Occ F))) (P : (system J S).straight.Pairing G),
      Band.Cover ((system J S).straight.points (system J S).matching.regular) G ∧
      (P.representatives.card = 6 ∨ P.representatives.card = 7) ∧ (cuts J S).card ≤ 2 ∧
      6 ≤ (G.filter fun g => g.label.1 = false).card ∧
      (G.filter fun g => g.label.1 = false).card ≤ 8 ∧
      5 ≤ (G.filter fun g => ¬ g.label.1 = false).card := by
  obtain ⟨F, S⟩ := Beta.certifiedSkeleton D I J
  exact ⟨F, S, six_or_seven J S (actual_counts J S)⟩

open DiskCount

/-- The finer disk analysis only needs the component assignment with
the retained fibers, the two cell graphs and the disk angle law. -/
theorem Assignment.counts {A : Type} [Fintype A] (L : Assignment A)
    (J : IncidenceGeometry I) (S : SkeletonCertificate F) (H : L.Geometry J S) :
    ∃ (G : Finset (Band (Occ F))) (P : (system J S).straight.Pairing G),
      Band.Cover ((system J S).straight.points (system J S).matching.regular) G ∧
      Counts (L.components J S H).rows P.representatives.card (J.junctions .source).card
        (J.junctions .target).card (G.filter fun g => g.label.1 = false).card
        (G.filter fun g => ¬ g.label.1 = false).card := by
  apply (L.components J S H).counts
  rw [L.total_split J S H]
  exact actual_counts J S

end CurvedDudeney.Direct.Carrier
