import CurvedDudeney.Direct.Branches
import CurvedDudeney.Direct.Size

/-!
The numerical bounds for the actual return pairing follow from the initial
polygon data, without a surface construction or an angle congruence.
-/

set_option autoImplicit false
noncomputable section
namespace CurvedDudeney.Direct.Carrier
open Beta
variable {D : Three} {I : Incidence D} {F : Skeleton I}

def initial (F : Skeleton I) := (layout F).lines.bands (layout F).outer

/-- The outstanding assertions about the original exterior intervals.
The false bit is the triangle. Only square tips may split. -/
structure PolygonCounts (J : IncidenceGeometry I) (F : Skeleton I) (split : ℕ) : Prop where
  source : 3 ≤ (J.junctions .source).card
  target : 2 ≤ (J.junctions .target).card
  limit : split ≤ 2
  opposite : (J.junctions .target).card = 2 → split = 0
  triangle : ((initial F).filter fun g => g.label.1 = false).card = 3 + (J.junctions .source).card
  square : ((initial F).filter fun g => ¬ g.label.1 = false).card + split =
    4 + (J.junctions .target).card

theorem cut_budget (J : IncidenceGeometry I) (S : SkeletonCertificate F) :
    (J.junctions .source).card + (J.junctions .target).card + (cuts J S).card ≤ 8 := by
  have le := Finset.card_le_card (triple_subset J)
  rw [tripleSites_card] at le
  exact (Nat.add_le_add_left ((cuts_le_triples J S).trans le) _).trans_eq (branch_budget J)

/-- Six or seven pairs and at most two added cuts, before counting disks. -/
theorem six_or_seven (J : IncidenceGeometry I) (S : SkeletonCertificate F) {split : ℕ}
    (polygons : PolygonCounts J F split) :
    ∃ (G : Finset (Band (Occ F))) (P : (system J S).straight.Pairing G),
      Band.Cover ((system J S).straight.points (system J S).matching.regular) G ∧
      (P.representatives.card = 6 ∨ P.representatives.card = 7) ∧ (cuts J S).card ≤ 2 ∧
      6 ≤ (G.filter fun g => g.label.1 = false).card ∧
      (G.filter fun g => g.label.1 = false).card ≤ 8 ∧
      5 ≤ (G.filter fun g => ¬ g.label.1 = false).card := by
  obtain ⟨G, P, cover, eq, _⟩ := exterior_returns J S
  have fin := (system J S).matching.finite_cuts
    ((system J S).finite_through (Physical.finite_stops (incidence J S)))
  have src := (system J S).straight.side_count (system J S).starting cover fin
    (fun a => a.1 = false)
  have tgt := (system J S).straight.side_count (system J S).starting cover fin
    (fun a => ¬ a.1 = false)
  have old := Finset.card_filter_add_card_filter_not (s := initial F) (fun g => g.label.1 = false)
  have new := Finset.card_filter_add_card_filter_not (s := G) (fun g => g.label.1 = false)
  have paired := P.count
  obtain ⟨t, s, lim, opp, a, b⟩ := polygons
  unfold initial at a b old
  rw [show (layout F).lines.outer = (layout F).outer from rfl] at src tgt
  rw [Lines.bands_card] at old
  refine ⟨G, P, cover, size_bounds t s lim opp (cut_budget J S)
    ?_ ?_ (by omega) (by omega)⟩
  · rw [src, a]
    omega
  · rw [tgt, ← b]
    omega

end CurvedDudeney.Direct.Carrier
