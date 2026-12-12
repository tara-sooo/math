import CurvedDudeney.Direct.SideCount
import CurvedDudeney.Direct.TipBounds

/-!
Convert the side subdivision to the initial bands of the return system.
The integer subtracted at the square is the number of actual junctions
at its four corners.
-/

set_option autoImplicit false
noncomputable section
namespace CurvedDudeney.Direct.Carrier
open Set Beta
open scoped Classical
variable {D : Three} {I : Incidence D} {F : Skeleton I}

theorem initial_count (U : ExteriorFacts D) (J : IncidenceGeometry I)
    (S : SkeletonCertificate F) (b : Bool) {n : ℕ} (B : Sides (phaseOfBit b) n) :
    ((initial F).filter fun g => g.label.1 = b).card + (splitTips J (phaseOfBit b)).card =
      n + (J.junctions (phaseOfBit b)).card := by
  unfold initial Lines.bands
  rw [Finset.filter_map, Finset.card_map]
  exact B.original_count U J S

theorem counts_of_sides (U : ExteriorFacts D) (J : IncidenceGeometry I)
    (S : SkeletonCertificate F) (T : Sides .source 3) (Q : Sides .target 4)
    (triangle : 3 ≤ (J.junctions .source).card)
    (square : 2 ≤ (J.junctions .target).card)
    (source : ∀ z ∈ J.junctions .source, ¬ OuterCorner .source z)
    (opposite : (J.junctions .target).card = 2 →
      ∀ z ∈ J.junctions .target, ¬ OuterCorner .target z)
    (avoid : ∀ i p q, i ∈ actualOwners D .target p → i ∈ actualOwners D .target q →
      dist p q ^ 2 = 2 * equalAreaSide ^ 2 → False) :
    PolygonCounts J F (splitTips J .target).card := by
  refine ⟨triangle, square, split_limit J avoid, fun h => no_split J _ (opposite h), ?_, ?_⟩
  · have h := initial_count U J S false T
    change ((initial F).filter fun g => g.label.1 = false).card + (splitTips J .source).card =
      3 + (J.junctions .source).card at h
    rwa [no_split J _ source, Nat.add_zero] at h
  · have eq : ((initial F).filter fun g => ¬ g.label.1 = false) =
        ((initial F).filter fun g => g.label.1 = true) := by
      apply Finset.filter_congr
      intro g _
      cases g.label.1 <;> simp
    rw [eq]
    exact initial_count U J S true Q

end CurvedDudeney.Direct.Carrier
