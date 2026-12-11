import CurvedDudeney.Alpha.CircularOrder
import CurvedDudeney.ArcPacking

set_option autoImplicit false

noncomputable section
namespace CurvedDudeney.Alpha
open Set

/-- Any closed arc on the circle between the two cutpoints equals one
of the two sides of a fixed cut pair. -/
theorem arcBetween_eq_one_of_cutPair {C A B P : Set Plane} {p q : Plane}
    (hAB : Schoenflies.IsCutPair C p q A B)
    (hP : Schoenflies.IsArcBetween P p q) (hsub : P ⊆ C) :
    P = A ∨ P = B := by
  obtain ⟨a, ha, has, haf⟩ := arc_of_upstream hP
  have hside := Beta.preconnected_avoids_two_cuts hAB.fst.isArc.isClosed hAB.snd.isArc.isClosed
    hAB.union_eq hAB.inter_eq (arc_upstream a).isPreconnected_diff
    (fun z hx => hsub (show z ∈ P from ha ▸ hx.1)) (fun _ hx => by
      rw [← has, ← haf]
      exact hx.2)
  have conclude (U : Set Plane) (hU : Schoenflies.IsArcBetween U p q)
      (h : Beta.arcOpen a ⊆ U) : P = U := by
    obtain ⟨b, hb, hbs, hbf⟩ := arc_of_upstream hU
    have hcl := closure_minimal h hU.isArc.isClosed
    rw [Beta.closure_arcOpen, ← hb] at hcl
    have hp : b.start ∈ a.carrier := by
      rw [hbs, ← has]
      exact Beta.arcEnd_mem a false
    have hq : b.finish ∈ a.carrier := by
      rw [hbf, ← haf]
      exact Beta.arcEnd_mem a true
    exact ha.symm.trans ((Beta.arc_eq_of_contained_endpoints a b hcl hp hq).trans hb)
  exact hside.elim (fun h => Or.inl (conclude A hAB.fst h))
    (fun h => Or.inr (conclude B hAB.snd h))

private theorem exitDet_flip (x p q : Plane) : exitDet x q p = -exitDet x p q := by
  unfold exitDet
  ring

theorem exitCCWBetween_not_reverse {x p z q : Plane}
    (h : ExitCCWBetween x p z q) : ¬ ExitCCWBetween x q z p := by
  intro hr
  unfold ExitCCWBetween at h hr
  rw [exitDet_flip x z q, exitDet_flip x p z, exitDet_flip x q p] at hr
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
    rcases hr with ⟨hr1, hr2⟩ | ⟨hr1, hr2⟩ | ⟨hr1, hr2⟩ <;>
    linarith only [h1, h2, hr1, hr2]

theorem exitCCWBetween_ne_endpoints {x p z q : Plane} (h : ExitCCWBetween x p z q) :
    z ≠ p ∧ z ≠ q := by
  constructor
  · intro he
    subst z
    unfold ExitCCWBetween at h
    have hself : exitDet x p p = 0 := by unfold exitDet; ring
    rw [hself, exitDet_flip x p q] at h
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> linarith
  · intro he
    subst z
    unfold ExitCCWBetween at h
    have hself : exitDet x q q = 0 := by unfold exitDet; ring
    rw [hself, exitDet_flip x p q] at h
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> linarith

/-- Reversing the endpoints exchanges the positive circular side with
the other side of the same cut pair. -/
theorem exitCCWArc_cutPair {x p q : Plane} {r : ℝ} (hr : 0 < r)
    (hp : dist p x = r) (hq : dist q x = r) (hne : p ≠ q) :
    Schoenflies.IsCutPair (Metric.sphere x r) p q (exitCCWArc x r p q) (exitCCWArc x r q p) := by
  obtain ⟨θ, hθ, hθ', hc, hs⟩ := exitAngle_exists hr hp hq hne
  obtain ⟨u, hu, hu', hd, he⟩ := exitAngle_exists hr hq hp hne.symm
  have hab := circleTrace_cutPair hr hp hθ hθ' hc hs
  have hba := circleTrace_cutPair hr hq hu hu' hd he
  have hb : Schoenflies.IsArcBetween (exitCCWArc x r q p) p q := hba.fst.reverse
  have hbC : exitCCWArc x r q p ⊆ Metric.sphere x r := by
    intro z hz
    exact hba.union_eq ▸ Or.inl hz
  rcases arcBetween_eq_one_of_cutPair hab hb hbC with h | h
  · let t := θ / 2
    let z := circleTrace x p t
    have hz : ExitCCWBetween x p z q :=
      (exitCCWBetween_circleTrace hr hp (by dsimp [t]; linarith)
        (by dsimp [t]; linarith) hθ hθ' hc hs).mpr (by dsimp [t]; linarith)
    have hzC : z ∈ Metric.sphere x r := Metric.mem_sphere.mpr ((circleTrace_dist x p t).trans hp)
    have hzRev : z ∈ exitCCWArc x r q p := h.symm ▸ Or.inr ⟨hzC, hz⟩
    rcases hzRev with hm | ⟨_, hr⟩
    · rcases Set.mem_insert_iff.mp hm with hq' | hp'
      · exact ((exitCCWBetween_ne_endpoints hz).2 hq').elim
      · exact ((exitCCWBetween_ne_endpoints hz).1 (Set.mem_singleton_iff.mp hp')).elim
    · exact (exitCCWBetween_not_reverse hz hr).elim
  · rwa [← h] at hab

/-- The first-exit crosscut of an actual owner chooses a positive
angular sector with the endpoints in one of their two possible orders. -/
theorem firstExit_positiveSector {D : Three} {c : Placement} {x : Plane}
    {i : Fin 3} {r : ℝ} (G : BoundaryGerms D c x i)
    (E : FirstExit G.incoming r) (F : FirstExit G.outgoing r) :
    let P := arcPrefix G.incoming E.parameter ∪ arcPrefix G.outgoing F.parameter
    Nonempty (PositiveExitSector (D.placed c i) P x E.point F.point r) ∨
      Nonempty (PositiveExitSector (D.placed c i) P x F.point E.point r) := by
  let P := arcPrefix G.incoming E.parameter ∪ arcPrefix G.outgoing F.parameter
  have hE : dist E.point x = r := by
    have h := E.distance
    rw [G.incomingStart] at h
    exact h
  have hF : dist F.point x = r := by
    have h := F.distance
    rw [G.outgoingStart] at h
    exact h
  have hne : E.point ≠ F.point := by
    intro h
    have hmeet : E.point ∈ G.incoming.carrier ∩ G.outgoing.carrier :=
      ⟨⟨E.parameter, rfl⟩, ⟨F.parameter, h.symm⟩⟩
    have hx : E.point = x := Set.mem_singleton_iff.mp (G.meet ▸ hmeet)
    exact firstExit_ne_start E (hx.trans G.incomingStart.symm)
  obtain ⟨A, B, hAB, e, he, hside⟩ := firstExit_actual_side G E F
  have hcycle := exitCCWArc_cutPair E.radius_pos hE hF hne
  have hActual : ActualSideAt (D.placed c i) A P x := ⟨e, he, hside⟩
  have make (p q : Plane) (hp : dist p x = r) (hq : dist q x = r) (hpq : p ≠ q)
      (h : ActualSideAt (D.placed c i) (exitCCWArc x r p q) P x) :
      Nonempty (PositiveExitSector (D.placed c i) P x p q r) := by
    obtain ⟨θ, hθ, hθ', hc, hs⟩ := exitAngle_exists E.radius_pos hp hq hpq
    exact ⟨⟨E.radius_pos, Metric.mem_sphere.mpr hp, Metric.mem_sphere.mpr hq,
      hpq, θ, hθ, hθ', hc, hs, h⟩⟩
  rcases arcBetween_eq_one_of_cutPair hcycle hAB.fst hAB.fst_subset with h | h
  · exact Or.inl (make E.point F.point hE hF hne (h ▸ hActual))
  · exact Or.inr (make F.point E.point hF hE hne.symm (h ▸ hActual))

/-- Interchange the two one-sided germs before choosing the positive
boundary orientation. The actual boundary and its neighborhood stay
the same. -/
def swapBoundaryGerms {D : Three} {c : Placement} {x : Plane} {i : Fin 3}
    (G : BoundaryGerms D c x i) : BoundaryGerms D c x i where
  incoming := G.outgoing
  outgoing := G.incoming
  incomingStart := G.outgoingStart
  outgoingStart := G.incomingStart
  incomingBoundary := G.outgoingBoundary
  outgoingBoundary := G.incomingBoundary
  meet := by rw [Set.inter_comm, G.meet]
  exhausts := by
    obtain ⟨ρ, hρ, h⟩ := G.exhausts
    exact ⟨ρ, hρ, by rwa [Set.union_comm G.outgoing.carrier G.incoming.carrier]⟩

/-- The sector has the outgoing germ first in positive circular order,
and its chosen side really is the owner's interior. -/
structure PositiveLocalSector (D : Three) (c : Placement) (x : Plane) (i : Fin 3)
    (r : ℝ) extends LocalSector D c x i r where
  actualSide : ActualSideAt (D.placed c i) (exitCCWArc x r outgoingExit.point incomingExit.point)
    (arcPrefix germs.incoming incomingExit.parameter ∪ arcPrefix germs.outgoing outgoingExit.parameter) x

theorem positiveLocalSector_of_exits {D : Three} {c : Placement} {x : Plane}
    {i : Fin 3} {r : ℝ} (G : BoundaryGerms D c x i)
    (E : FirstExit G.incoming r) (F : FirstExit G.outgoing r) :
    Nonempty (PositiveLocalSector D c x i r) := by
  rcases firstExit_positiveSector G E F with hS | hS
  · obtain ⟨S⟩ := hS
    let G' := swapBoundaryGerms G
    let L : LocalSector D c x i r :=
      ⟨G', F, E, S.angle, S.positive, S.lessFull, S.cosine, S.sine⟩
    refine ⟨⟨L, ?_⟩⟩
    change ActualSideAt (D.placed c i) (exitCCWArc x r E.point F.point)
      (arcPrefix G.outgoing F.parameter ∪ arcPrefix G.incoming E.parameter) x
    rw [Set.union_comm]
    exact S.actual
  · obtain ⟨S⟩ := hS
    exact ⟨⟨⟨G, E, F, S.angle, S.positive, S.lessFull, S.cosine, S.sine⟩, S.actual⟩⟩

end CurvedDudeney.Alpha
