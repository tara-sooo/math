import CurvedDudeney.Direct.Exceptional
import CurvedDudeney.Direct.PairedSides

/-!
The exceptional case forces two opposite whole sides to be mates in
the actual return system. Their endpoint disks are distinct and contain
no branch. At least one of them cannot carry a full triangle normal.
-/

set_option autoImplicit false
noncomputable section
namespace CurvedDudeney.Direct.Carrier
open Set Beta DiskCount
variable {D : Three} {I : Incidence D} {F : Skeleton I}

private theorem bary_on_edge (k : Fin 3) :
    ∃ i, ∀ t, Eta.heightBary (triEdge k t) i = 0 := by
  fin_cases k
  · refine ⟨2, fun t => ?_⟩
    change Eta.heightBary (triEdge 0 t) 2 = 0
    norm_num [Eta.heightBary]
  · refine ⟨1, fun t => ?_⟩
    change Eta.heightBary (triEdge 1 t) 1 = 0
    norm_num [Eta.heightBary, Eta.h]
  · refine ⟨0, fun t => ?_⟩
    change Eta.heightBary (triEdge 2 t) 0 = 0
    rw [tri2]
    change Real.sqrt 3 - (Real.sqrt 3 * (2 - t) + Real.sqrt 3 * t) / 2 = 0
    ring

theorem triangle_tip_of_three (J : IncidenceGeometry I) (S : SkeletonCertificate F)
    (three : (J.junctions .source).card = 3) (a : Occ F)
    (out : a ∈ (layout F).outer) (bit : a.1 = false) :
    ∃ t, (t = 0 ∨ t = len a.2) ∧ OuterCorner .source (chart a t) := by
  refine triangle_tip (exteriorFacts D) J S (triangleSides Eta.triangle_edge_frontier) ?_ out bit
  intro k s t hs ht
  obtain ⟨i, hi⟩ := bary_on_edge k
  by_contra ne
  exact different_sides J three hs ht ne (hi s) (hi t) rfl

namespace Assignment
variable {A : Type} [Fintype A] (L : Assignment A)
  {J : IncidenceGeometry I} {S : SkeletonCertificate F} {G : Finset (Band (Occ F))}

theorem exceptional_pair (H : L.Geometry J S) (ends : L.KeepsEnds F)
    (P : (system J S).straight.Pairing G)
    (cover : Band.Cover ((system J S).straight.points (system J S).matching.regular) G)
    (counts : Counts (L.components J S H).rows P.representatives.card (J.junctions .source).card
      (J.junctions .target).card (G.filter fun g => g.label.1 = false).card
      (G.filter fun g => ¬ g.label.1 = false).card)
    (six : P.representatives.card = 6) (two : total (L.components J S H).rows sd = 2) :
    L.PairedSides P.mate := by
  obtain ⟨eq, sides, _⟩ := exceptional_geometry J S (L.components J S H) P cover counts six two
  obtain ⟨src, tgt⟩ : (J.junctions .source).card = 3 ∧ (J.junctions .target).card = 2 := by
    rcases (alternatives counts).2 with ordinary | seven | exceptional <;> omega
  obtain ⟨x, y, _, sites, nx, ny, across⟩ := Eta.squareTwoJunctionsOpposite D I J tgt
  exact L.paired_sides H ends P cover counts two eq sides (blocked_pair sites nx ny across)
    (triangle_tip_of_three J S src)
    (fun _ => square_full (exteriorFacts D) J S (squareSides Eta.square_edge_frontier) rfl rfl)

/-- The two square disks have no triple and no double exterior junction.
The conclusion refers to actual marked sites, not only to the numeric row. -/
theorem no_branch_at_tip (H : L.Geometry J S) {jT jS LT LS : ℕ}
    (counts : Counts (L.components J S H).rows 6 jT jS LT LS)
    (two : total (L.components J S H).rows sd = 2)
    {p : Plane} (hp : OuterCorner .target p) :
    branchesIn J (L.region (L.locate (true, p))) = ∅ := by
  classical
  let i := L.locate (true, p)
  have mem : L.row J S i ∈ (L.components J S H).rows :=
    List.mem_map.mpr ⟨i, by simp, rfl⟩
  have pos : 0 < (L.row J S i).s := Finset.card_pos.mpr
    (show (L.atLevel i true (corners .target)).Nonempty from
      ⟨p, Finset.mem_filter.mpr ⟨(mem_corners _ _).mpr hp, rfl⟩⟩)
  exact Finset.card_eq_zero.mp (exceptionalRows counts two _ mem pos).2.2.2.2.1

def HasNormal (J : IncidenceGeometry I) (r : A) :=
  ∃ p ∈ J.junctions .source, L.locate (false, p) = r ∧ FullNormal D p

/-- A precise remaining obstruction. One flag of the forced pair lies
in a branch-free disk with no full normal at any of its T junctions. -/
theorem exceptional_endpoint (H : L.Geometry J S) (ends : L.KeepsEnds F)
    (P : (system J S).straight.Pairing G)
    (cover : Band.Cover ((system J S).straight.points (system J S).matching.regular) G)
    (counts : Counts (L.components J S H).rows P.representatives.card (J.junctions .source).card
      (J.junctions .target).card (G.filter fun g => g.label.1 = false).card
      (G.filter fun g => ¬ g.label.1 = false).card)
    (six : P.representatives.card = 6) (two : total (L.components J S H).rows sd = 2) :
    ∃ (g : ↥G) (a b : Occ F) (i j : Fin 4) (s : ℝ),
      g.val = (layout F).lines.whole a ∧ (P.mate g).val = (layout F).lines.whole b ∧
      WholeSide G i a ∧ WholeSide G j b ∧ Across i j ∧ (s = 0 ∨ s = len a.2) ∧
      branchesIn J (L.region (L.locate (siteAt a s))) = ∅ ∧
      ¬ L.HasNormal J (L.locate (siteAt a s)) := by
  obtain ⟨g, a, b, i, j, ga, gb, ha, hb, opp, diff⟩ :=
    L.exceptional_pair H ends P cover counts six two
  have ban := (exceptional_geometry J S (L.components J S H) P cover counts six two).2.2
  have missing : ∃ s, (s = 0 ∨ s = len a.2) ∧ ¬ L.HasNormal J (L.locate (siteAt a s)) := by
    by_cases left : L.HasNormal J (L.locate (siteAt a 0))
    · refine ⟨_, .inr rfl, ?_⟩
      obtain ⟨p, hp, ep, np⟩ := left
      rintro ⟨q, hq, eq, nq⟩
      exact ban p hp q hq (fun e => diff (ep.symm.trans (e.symm ▸ eq))) np nq
    · exact ⟨_, .inl rfl, left⟩
  obtain ⟨s, hs, no⟩ := missing
  refine ⟨g, a, b, i, j, s, ga, gb, ha, hb, opp, hs, ?_, no⟩
  rw [six] at counts
  unfold siteAt
  rw [ha.1]
  exact L.no_branch_at_tip H counts two (ha.tips hs)

end Assignment
end CurvedDudeney.Direct.Carrier
