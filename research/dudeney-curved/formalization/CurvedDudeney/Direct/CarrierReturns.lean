import CurvedDudeney.Direct.CarrierLocal
import CurvedDudeney.Direct.Reduction

/-!
Exterior returns on an actual selected skeleton. The exceptional sites are
exactly the two finite lists of interior triples, tagged by placement.
Only inclusion in those lists is claimed for the actual stops.
-/

set_option autoImplicit false
noncomputable section
namespace CurvedDudeney.Direct.Carrier
open Set Beta
open scoped Classical
variable {D : Three} {I : Incidence D} {F : Skeleton I}

private theorem strict_between (u : Motion) {l r t v : ℝ}
    (h : t ∈ Ioo l r) (sub : ∀ s ∈ Ioo l r, u.eval s ∈ Icc 0 v) :
    u.eval t ∈ Ioo 0 v := by
  obtain ⟨p, hp, hp'⟩ := exists_between h.1
  obtain ⟨q, hq, hq'⟩ := exists_between h.2
  have left := sub p ⟨hp, hp'.trans h.2⟩
  have right := sub q ⟨h.1.trans hq, hq'⟩
  cases e : u.flip <;> simp only [Motion.eval, e, Bool.false_eq_true, if_false, if_true,
    mem_Icc, mem_Ioo] at left right ⊢ <;> constructor <;> linarith

theorem ordinary_contact (J : IncidenceGeometry I) (S : SkeletonCertificate F)
    (x : Pt F) (he : x.label ∉ (layout F).outer) (ht : loc x ∉ J.triples (phase x.label)) :
    ∃ y, (layout F).contact x y := by
  obtain ⟨j, l, r, diff, hx, sub, covers⟩ := shared_interval J x he ht
  obtain ⟨b, side, own, line, inside⟩ :=
    find_partner J S x.label diff (hx.1.trans hx.2) sub covers
  let u := (layout F).change x.label b
  have spec (t : ℝ) : chart b (u.eval t) = chart x.label t :=
    (layout F).change_spec line t
  have mid : u.eval x.pos ∈ Ioo 0 (len b.2) := by
    apply strict_between u hx
    intro s hs
    obtain ⟨t, mem, eq⟩ := inside ⟨s, hs, rfl⟩
    have same : u.eval s = t := chart_inj b ((spec s).trans eq.symm)
    rwa [same]
  let y : Pt F := ⟨b, u.eval x.pos, mid⟩
  refine ⟨y, Prod.ext side.symm (spec x.pos).symm, ?_, line⟩
  exact fun e => diff ((congrArg owner e).trans own)

def tripleSites (J : IncidenceGeometry I) : Finset (Bool × Plane) :=
  (J.triples .source).image (fun p => (false, p)) ∪
  (J.triples .target).image (fun p => (true, p))

theorem mem_tripleSites (J : IncidenceGeometry I) (b : Bool) (z : Plane) :
    (b, z) ∈ tripleSites J ↔ z ∈ J.triples (phaseOfBit b) := by
  cases b <;> simp [tripleSites, phaseOfBit]

theorem tripleSites_card (J : IncidenceGeometry I) :
    (tripleSites J).card = I.interiorTriples .source + I.interiorTriples .target := by
  unfold tripleSites
  rw [Finset.card_union_of_disjoint, Finset.card_image_of_injective _ (Prod.mk_right_injective _),
    Finset.card_image_of_injective _ (Prod.mk_right_injective _),
    J.tripleCountExact, J.tripleCountExact]
  apply Finset.disjoint_left.mpr
  rintro p hp hq
  obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hp
  simp at hq

/-- All three physical incidence clauses follow from the old certificates. -/
theorem incidence (J : IncidenceGeometry I) (S : SkeletonCertificate F) :
    (layout F).Incidence (tripleSites J) where
  unique := unique_contact J S
  exterior := exterior_free J S
  ordinary x he ht := ordinary_contact J S x he
    (fun h => ht ((mem_tripleSites J x.label.1 (loc x)).mpr h))

theorem stop_triple (J : IncidenceGeometry I) (S : SkeletonCertificate F)
    {x : Pt F} (h : x ∈ (layout F).lines.stops) :
    InteriorTriple D (phase x.label) (loc x) :=
  (J.tripleExact _ _).mp ((mem_tripleSites J x.label.1 (loc x)).mp
    (Physical.stop_marked (incidence J S) h))

abbrev system (J : IncidenceGeometry I) (S : SkeletonCertificate F) :=
  Physical.compatible (incidence J S)

def cuts (J : IncidenceGeometry I) (S : SkeletonCertificate F) : Finset (Pt F) :=
  ((system J S).matching.finite_cuts
    ((system J S).finite_through (Physical.finite_stops (incidence J S)))).toFinset

/-- The paired exterior intervals of the selected skeleton, with a common
return time on each interval, no self-pair, and continuous extensions
available through Pairing.ends. -/
theorem exterior_returns (J : IncidenceGeometry I) (S : SkeletonCertificate F) :
    ∃ (G : Finset (Band (Occ F))) (P : (system J S).straight.Pairing G),
      Band.Cover ((system J S).straight.points (system J S).matching.regular) G ∧
      2 * P.representatives.card = (layout F).outer.card + (cuts J S).card ∧
      (cuts J S).card ≤ (Physical.finite_stops (incidence J S)).toFinset.card :=
  Physical.exterior_returns (incidence J S)

end CurvedDudeney.Direct.Carrier
