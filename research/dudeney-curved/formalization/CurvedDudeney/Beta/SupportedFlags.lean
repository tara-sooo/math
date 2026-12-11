import CurvedDudeney.Alpha.FlagNeighbors
import CurvedDudeney.Beta.SupportedGerms

set_option autoImplicit false

noncomputable section
namespace CurvedDudeney.Beta
open Set Alpha

def FlagSupported {D : Three} {I : Incidence D} {c : Placement} {x : Plane}
    (F : Skeleton I) (L : ActualFlagLink D c x) (a : FaceFlag D c x) : Prop :=
  ∃ i : Fin 3, a.1.val = some i ∧ GermSupported F c i x (flagArc L.germs a)

theorem FlagSupported.partner {D : Three} {I : Incidence D} {F : Skeleton I}
    {c : Placement} {x : Plane} (J : IncidenceGeometry I) (S : SkeletonCertificate F)
    (T : TwoCuts (outerRegion c) (D.placed c)) (L : ActualFlagLink D c x)
    (a : FaceFlag D c x) (ha : FlagSupported F L a) : FlagSupported F L (L.partner a) := by
  obtain ⟨i, hi, hs⟩ := ha
  have haB := flagArc_boundary L.germs a
  rw [hi] at haB
  have hbB := flagArc_boundary L.germs (L.partner a)
  cases htag : (L.partner a).1.val with
  | none =>
    exfalso
    rw [htag] at hbB
    obtain ⟨ρ, hρ, he⟩ := L.matching a
    exact GermSupported.not_exterior J S T (flagArc_start L.germs a) haB hs
      ⟨ρ, hρ, fun _ hz => hbB (he.le hz).1⟩
  | some j =>
    rw [htag] at hbB
    have hne : i ≠ j := by
      intro he
      exact L.otherFace a (Subtype.ext (htag.trans ((congrArg some he).symm.trans hi.symm)))
    exact ⟨j, htag, GermSupported.across J S T haB hbB hne (L.matching a) hs⟩

/-- The real face part of the link gives the same two owner germs
that can be used to test two-sided support. -/
def ownerGermsOfLink {D : Three} {c : Placement} {x : Plane}
    (L : ActualFlagLink D c x) (f : IncidentFace D c x) {i : Fin 3}
    (hf : f.val = some i) : BoundaryGerms D c x i where
  incoming := (L.germs f).incoming
  outgoing := (L.germs f).outgoing
  incomingStart := (L.germs f).incomingStart
  outgoingStart := (L.germs f).outgoingStart
  incomingBoundary := by simpa only [hf, linkFaceBoundary] using (L.germs f).incomingBoundary
  outgoingBoundary := by simpa only [hf, linkFaceBoundary] using (L.germs f).outgoingBoundary
  meet := (L.germs f).meet
  exhausts := by simpa only [hf, linkFaceBoundary] using (L.germs f).exhausts

theorem twoSidedSupport_iff_flags {D : Three} {I : Incidence D} {F : Skeleton I}
    (C : ClosureDecomposition F) {c : Placement} (p : IntrinsicPoint D)
    (L : ActualFlagLink D c (physical c p)) (f : IncidentFace D c (physical c p))
    (hf : f.val = some p.owner) :
    TwoSidedSupport F p ↔ FlagSupported F L (f, false) ∧ FlagSupported F L (f, true) := by
  rw [twoSidedSupport_iff_germs C c p (ownerGermsOfLink L f hf)]
  constructor
  · rintro ⟨hi, ho⟩
    exact ⟨⟨p.owner, hf, hi⟩, ⟨p.owner, hf, ho⟩⟩
  · rintro ⟨⟨i, hi, hs⟩, ⟨j, hj, ht⟩⟩
    have hie : i = p.owner := Option.some.inj (hi.symm.trans hf)
    have hje : j = p.owner := Option.some.inj (hj.symm.trans hf)
    rw [hie] at hs
    rw [hje] at ht
    exact ⟨hs, ht⟩

theorem FlagSupported.no_twoStraightGerms {D : Three} {I : Incidence D} {F : Skeleton I}
    {c : Placement} {x : Plane} (S : SkeletonCertificate F)
    (L : ActualFlagLink D c x) (a : FaceFlag D c x) {i : Fin 3}
    (hi : a.1.val = some i) (ha : FlagSupported F L a) :
    ¬ TwoStraightGerms D c x i := by
  obtain ⟨j, hj, hs⟩ := ha
  have he : j = i := Option.some.inj (hj.symm.trans hi)
  rw [he] at hs
  have haB := flagArc_boundary L.germs a
  rw [hi] at haB
  intro h
  obtain ⟨G, hin, hout⟩ := h
  have hm := sameGerm_of_local_boundary G (flagArc L.germs a) (flagArc_start L.germs a)
    ⟨1, zero_lt_one, inter_subset_left.trans haB⟩
  apply GermSupported.not_straight S (flagArc_start L.germs a) haB hs
  rcases hm with h | h
  · exact (locallyStraightGerm_congr (flagArc_start L.germs a) G.incomingStart h).mpr hin
  · exact (locallyStraightGerm_congr (flagArc_start L.germs a) G.outgoingStart h).mpr hout

end CurvedDudeney.Beta
