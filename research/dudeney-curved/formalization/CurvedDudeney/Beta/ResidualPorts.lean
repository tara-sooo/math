import CurvedDudeney.Beta.ActualResidual
import CurvedDudeney.EnumerationFree.FiniteGraph

set_option autoImplicit false

noncomputable section
namespace CurvedDudeney.Beta
open Set

/-- On a two-sided supported neighborhood the base point itself belongs
to the residual closure. -/
theorem twoSidedSupport_mem_closure {D : Three} {I : Incidence D} {F : Skeleton I}
    {p : IntrinsicPoint D} (hp : TwoSidedSupport F p) :
    p.point ∈ residualClosure F p.owner := by
  obtain ⟨r, hr, hball⟩ := hp
  exact (hball ⟨p.onBoundary, Metric.mem_ball_self hr⟩).1

/-- The ports left after taking out the marked and added ones pair up
by the actual ordinary contact in their own placement. -/
theorem residualPorts_count {D : Three} {I : Incidence D} {F : Skeleton I}
    (J : IncidenceGeometry I) (S : SkeletonCertificate F) :
    ∃ pairs : ℕ, 2 * (residualCuts F).card =
      (residualMarkedPorts F).card + 2 * pairs + (residualAddedPorts F).card := by
  classical
  let C := residualCutPorts F
  let M := residualMarkedPorts F
  let A := residualAddedPorts F
  let P := (C \ M) \ A
  have hMC : M ⊆ C := by
    intro x hx
    exact (residualCutPorts_exact F x).mpr ((residualMarkedPorts_exact F x).mp hx).1
  have hAC : A ⊆ C \ M := by
    intro x hx
    obtain ⟨hcut, hunmarked, _⟩ := (residualAddedPorts_exact F x).mp hx
    exact Finset.mem_sdiff.mpr ⟨(residualCutPorts_exact F x).mpr hcut,
      fun hm => hunmarked ((residualMarkedPorts_exact F x).mp hm).2⟩
  have partner (x : P) :
      ∃ y : P, Ordinary I x.val.2 x.val.1 y.val.1 ∧ y.val.2 = x.val.2 := by
    obtain ⟨hx, hxA⟩ := Finset.mem_sdiff.mp x.property
    obtain ⟨hxC, hxM⟩ := Finset.mem_sdiff.mp hx
    have hcut := (residualCutPorts_exact F x.val).mp hxC
    obtain ⟨hxs, hxm⟩ := (residualCuts_exact F x.val.1).mp hcut
    have hunmarked : ¬ MarkedPort I x.val :=
      fun hm => hxM ((residualMarkedPorts_exact F x.val).mpr ⟨hcut, hm⟩)
    have hext := residualClosure_unmarked_not_exterior J S x.val.2 x.val.1
      (twoSidedSupport_mem_closure hxs) hunmarked
    obtain ⟨q, hq⟩ := ordinary_exists_of_not_exterior J x.val.2 x.val.1 hunmarked hext
    have hqs := twoSidedSupport_forward J S hq hxs
    have hqm : Marked I q := by
      by_contra hn
      exact hxA ((residualAddedPorts_exact F x.val).mpr ⟨hcut, hunmarked, q, hq, hqs, hn⟩)
    let y : ResidualPort D := (q, x.val.2)
    have hyCut : q ∈ residualCuts F := (residualCuts_exact F q).mpr ⟨hqs, hqm⟩
    have hyC : y ∈ C := (residualCutPorts_exact F y).mpr hyCut
    have hyM : y ∉ M := fun hm => hq.2.2.2 ((residualMarkedPorts_exact F y).mp hm).2
    have hyA : y ∉ A := by
      intro ha
      obtain ⟨_, _, z, hz, _, hzm⟩ := (residualAddedPorts_exact F y).mp ha
      have he : z = x.val.1 := J.localUnique x.val.2 q z x.val.1
        hq.2.2.2 hz.1 hq.1.symm hz.2.1 hq.2.1.symm
      apply hzm
      rw [he]
      exact hxm
    exact ⟨⟨y, Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨hyC, hyM⟩, hyA⟩⟩, hq, rfl⟩
  choose mate hmate hcolor using partner
  have hinv : Function.Involutive mate := by
    intro x
    have hback : Ordinary I x.val.2 (mate x).val.1 (mate (mate x)).val.1 := by
      simpa only [hcolor x] using hmate (mate x)
    have he := J.localUnique x.val.2 (mate x).val.1 (mate (mate x)).val.1 x.val.1
      (hmate x).2.2.2 hback.1 (hmate x).1.symm hback.2.1 (hmate x).2.1.symm
    exact Subtype.ext (Prod.ext he ((hcolor (mate x)).trans (hcolor x)))
  have hfree (x : P) : mate x ≠ x := by
    intro h
    exact (hmate x).1 (congrArg (fun y : P => y.val.1.owner) h).symm
  obtain ⟨pairs, hP⟩ := EnumerationFree.paired_card_even mate hinv hfree
  have hPc : P.card = 2 * pairs := by simpa only [Fintype.card_coe] using hP
  have hcm : (C \ M).card + M.card = C.card := Finset.card_sdiff_add_card_eq_card hMC
  have hca : P.card + A.card = (C \ M).card := Finset.card_sdiff_add_card_eq_card hAC
  have hcc : C.card = 2 * (residualCuts F).card := residualCutPorts_card F
  change ∃ pairs : ℕ, 2 * (residualCuts F).card = M.card + 2 * pairs + A.card
  exact ⟨pairs, by omega⟩

end CurvedDudeney.Beta
