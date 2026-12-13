import CurvedDudeney.Direct.ActualPolygons
import CurvedDudeney.Direct.ClosedReturns
import CurvedDudeney.Direct.StripVisits

/-!
A vertical fiber of a cylinder is indexed by the owner and the boundary
point in the unplaced piece. On a regular return both ends are unmarked,
and no kept point on any closed carrier can index the same fiber.
-/
set_option autoImplicit false
noncomputable section
namespace CurvedDudeney.Direct.Carrier
open Set Beta
variable {D : Three} {I : Incidence D} {F : Skeleton I}
  {J : IncidenceGeometry I} {S : SkeletonCertificate F}

def baseAt (a : Occ F) (t : ℝ) := (owner a, raw a.2 t)
def base (x : Pt F) := baseAt x.label x.pos

theorem base_boundary (x : Pt F) : (base x).2 ∈ frontier (D.pieces (base x).1) :=
  (boundary_iff (phase x.label) (owner x.label) _).mp (band_boundary _ (loc_mem x))

private theorem base_coord (J : IncidenceGeometry I) (S : SkeletonCertificate F)
    (x : Pt F) (a : Occ F) {t : ℝ} (ht : t ∈ Icc 0 (len a.2))
    (bit : x.label.1 = a.1) (same : base x = baseAt a t) : x.label = a ∧ x.pos = t := by
  have own : owner x.label = owner a := congrArg Prod.fst same
  have point : raw x.label.2 x.pos = raw a.2 t := congrArg Prod.snd same
  apply closed_unique J S x a ht bit own
  unfold loc
  rw [chart_apply, chart_apply, point]
  unfold motion phase
  rw [bit, own]

private theorem opposite_bit : ∀ a b : Bool, a ≠ b → (!a) = b := by decide

theorem base_eq (J : IncidenceGeometry I) (S : SkeletonCertificate F)
    {x y : Pt F} (same : base x = base y) : x = y ∨ Lines.swap x = y := by
  have one (z : Pt F) (bit : z.label.1 = y.label.1) (eq : base z = base y) : z = y := by
    obtain ⟨a, t⟩ := base_coord J S z y.label
      (Ioo_subset_Icc_self (show y.pos ∈ Ioo 0 (len y.label.2) from y.interior)) bit eq
    exact (system J S).straight.unique _ _ a t
  by_cases bit : x.label.1 = y.label.1
  · exact .inl (one x bit same)
  · exact .inr (one (Lines.swap x) (opposite_bit _ _ bit) same)

theorem return_avoids_kept {x : Pt F} (ret : (system J S).matching.onReturn x)
    {a : Occ F} {t : ℝ} (off : kept J S a t) : base x ≠ baseAt a t := by
  intro eq
  by_cases bit : x.label.1 = a.1
  · obtain ⟨lab, pos⟩ := base_coord J S x a off.1 bit eq
    exact off.2 x lab pos ret
  · have otherBit : x.label.1 = (other a).1 := (opposite_bit _ _ (Ne.symm bit)).symm
    obtain ⟨lab, pos⟩ := base_coord J S x (other a) off.1 otherBit eq
    exact (kept_other J S off).2 x lab pos ret

private theorem corner_frontier {c : Placement} {p : Plane} (hp : p ∈ outerRegion c)
    (tip : OuterCorner c p) : p ∈ frontier (outerRegion c) := by
  cases c
  · have vertex : ∃ i, p = Alpha.triangleCorner i := by
      rcases tip with ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩
      · exact ⟨0, plane_eq a b⟩
      · exact ⟨1, plane_eq a b⟩
      · exact ⟨2, plane_eq a b⟩
    obtain ⟨i, rfl⟩ := vertex
    exact Alpha.triangleCorner_frontier_general i
  · exact Eta.square_edge_frontier hp (tip.1.imp_right Or.inl)

/-- An interior triple on the open carrier would be a through state,
since two different straight-through owners cannot share a triple. -/
theorem return_not_mark {x : Pt F} (ret : (system J S).matching.onReturn x) :
    ¬ ActualMark D (phase x.label) (loc x) := by
  rintro (tip | junction | triple)
  · have mem := Alpha.placedSubset D _ _ (Alpha.frontierPlacedSubset D _ _
      (band_boundary _ (loc_mem x)))
    exact (exterior_regular J x (corner_frontier mem tip)).1 tip
  · exact (exterior_regular J x junction.1).2 ((J.junctionExact _ _).mpr junction)
  · apply (system J S).matching.through_off_return _ ret
    refine ⟨(Lines.switch_fixed x).mpr ?_, fun ext => ?_⟩
    · rintro ⟨y, overlap⟩
      have contact := ((layout F).overlap_iff _ _).mp overlap
      exact contact_distinct S contact
        (triple_owner J x y (contact_phase contact) (congrArg Prod.snd contact.1) triple)
    · exact ((outer_iff _).mp ext (loc_mem x)).2 triple.1

theorem return_unmarked {x : Pt F} (ret : (system J S).matching.onReturn x) :
    ∀ c, (base x).2 ∉ I.marks c (base x).1 := by
  have one (y : Pt F) (h : (system J S).matching.onReturn y) :
      (base y).2 ∉ I.marks (phase y.label) (base y).1 := by
    let p : IntrinsicPoint D := ⟨_, _, base_boundary y⟩
    intro mark
    have actual := (J.markExact (phase y.label) p).mp mark
    rw [physical_eq_motion] at actual
    exact return_not_mark (J := J) (S := S) h actual
  intro c
  by_cases eq : c = phase x.label
  · rw [eq]
    exact one x ret
  · have alt : c = phase (Lines.swap x).label := by
      simp only [phase, Lines.swap] at eq ⊢
      cases b : x.label.1 <;> cases c <;> simp [b, phaseOfBit] at eq ⊢
    rw [alt]
    exact one (Lines.swap x) ((system J S).matching.onReturn_congruence ret)

end CurvedDudeney.Direct.Carrier
