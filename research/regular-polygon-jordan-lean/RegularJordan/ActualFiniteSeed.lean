import RegularJordan.ActualBoundaryCircuit
import RegularJordan.MaterialBandCounts
import RegularJordan.ActualSaturation
import RegularJordan.PolyContactLift
import RegularJordan.ForestMotion
import RegularJordan.PlaneTrace

/-! The even-fiber alternative cannot contain a marked seed outside the
selected closed carriers on a cut material circle. Only the seed's own
numbered rectangle has to be covered by its two wings; unrelated unused
materials are not postulated absent. The whole-circle case uses the
strict forest bound, separately. -/
set_option autoImplicit false
noncomputable section
namespace RegularJordan.OutsideContact
open CurvedDudeney RegularPolygonJordan RegularPolygonJordan.Dynamics Set Function
open ActualSlots MaterialWing MaterialRoute ActualSlots.Cap.Circuit
open scoped Classical
variable {X Y : Set Plane} {D : Dissection X Y 3} {d : System D}

theorem kept_closed (d : System D) (i : Fin 3) : IsClosed (kept d i) := by
  obtain ⟨n,a,b,_,_,eq⟩ := enumerate d i
  rw [eq]
  apply isClosed_iUnion_of_finite
  intro k
  rw [segment_eq_image_lineMap]
  exact (isCompact_Icc.image AffineMap.lineMap_continuous).isClosed

theorem actual_wing_kept (v : Visit d) (e : Bool) : MaterialWing.wing v e⊆kept d v.owner := by
  rintro _ ⟨t,ht,rfl⟩
  have closed : IsClosed (v.coord ⁻¹' kept d v.owner) :=
    (kept_closed d v.owner).preimage v.unit_speed.continuous
  have openPart : v.1.1.1 ⊆ v.coord ⁻¹' kept d v.owner := by
    intro s hs
    obtain ⟨u,_,_,_,_,eq⟩ := v.actual hs
    have H := state_inside d ((F d)^[v.2.val] u)
    rw [eq] at H
    exact H
  apply closure_minimal openPart closed
  obtain ⟨left,mid,right,eq⟩ := bounds v.1
  rw [eq,closure_Ioo (left.trans (mid.trans right)).ne]
  cases e
  · exact ⟨ht.1,ht.2.trans (mid.le.trans right.le)⟩
  · exact ⟨(left.le.trans mid.le).trans ht.1,ht.2⟩

theorem end_wing_kept (q : Rect.R d) (e : Bool) : actualWing q e⊆kept d q.val.1 := by
  have own : (occurrence q e).1.owner=q.1.1 :=
    congrArg Prod.fst ((Rect.actual (q,e)).choose_spec)
  exact own ▸ actual_wing_kept (occurrence q e).1 (occurrence q e).2

theorem finite_cut_seed (a : ActualSlots.State d) (notKept : a.intrinsic∉kept d a.slot.1)
    (cut : Nonempty (Index d a.slot.1)) (full : ∀ b,(⋃ z : Cap.Port d b,Cap.fullClosed z)=Cap.rim d b)
    (size : Nat.card (Graph.Edge a.slot) ≤ Nat.card (Graph.Vertex a.slot)) : Graph.finiteAt a := by
  classical
  let p := a.slot
  letI := Fintype.ofFinite (Graph.Edge p)
  letI := Fintype.ofFinite (Graph.Vertex p)
  letI := Fintype.ofFinite (Loop full p)
  letI := Fintype.ofFinite (Side p)
  letI := Fintype.ofFinite (Rect.Selected p)
  let base (j : Loop full p) := Graph.whereAt p (node j.out.val) j.out.2
  let x (j : Loop full p) := position d (node j.out.val)
  have each (j : Loop full p) : ∃ l : Graph.Path p (base j) (base j),
      l.place Graph.owner D.motion (x j)=x j ∧
      (∀ k,l.hits k=(closedTrail full p j).tally (Graph.edgeWeight k)) ∧
      ∀ i z,l.uses Graph.owner D.motion i z (x j)=(closedTrail full p j).tally (Graph.fiberWeight i z) :=
    Graph.physical_census j.out.2 (closedTrail full p j)
  choose W close hit use using each
  have twice (k : Graph.Edge p) : Even (∑ j,(W j).hits k) := by
    simp_rw [hit]
    rw [complete_census full p _ (fun _=>rfl)]
    exact paired_edges p k
  have small : Fintype.card (Graph.Edge p) ≤ Fintype.card (Graph.Vertex p) := by
    simpa only [← Nat.card_eq_fintype_card] using size
  rcases Incidence.finite_or_even_on_plane Incidence.euclideanToComplex (Graph.root p) (Graph.connected p)
    small Graph.owner D.motion base W x close twice with finite|even
  · exact fun v=>finite _ v (position d a)
  · have fibers : ∀ z : Fin 3 × Plane, Even (∑ q : Rect.Selected p,
        ((if fiber q.val false=z then 1 else 0:ℤ)+(if fiber q.val true=z then 1 else 0))) := by
      rintro ⟨i,z⟩
      have h := even i z
      simp_rw [use] at h
      rw [complete_census full p _ (fun _=>rfl),actual_fibers p i z] at h
      exact h
    let q : Rect.Selected p := ⟨⟨a.slot,cut⟩,.refl⟩
    have h := (even_covers p fibers q).le a.inside
    exact (notKept (h.elim (fun x => end_wing_kept q.val false x) (fun x => end_wing_kept q.val true x))).elim

theorem finite_seed (a : ActualSlots.State d) (notKept : a.intrinsic∉kept d a.slot.1)
    (full : ∀ b,(⋃ z : Cap.Port d b,Cap.fullClosed z)=Cap.rim d b)
    (small : Nat.card (Graph.Edge a.slot) ≤ Nat.card (Graph.Vertex a.slot))
    (whenWhole : Nonempty (Graph.Whole a.slot) →
      Nat.card (Graph.Edge a.slot)<Nat.card (Graph.Vertex a.slot)) : Graph.finiteAt a := by
  classical
  by_cases cut : Nonempty (Index d a.slot.1)
  · exact finite_cut_seed a notKept cut full small
  · let p := a.slot
    letI := Fintype.ofFinite (Graph.Edge p)
    letI := Fintype.ofFinite (Graph.Vertex p)
    have w : Nonempty (Graph.Whole p) := ⟨⟨⟨p,.refl⟩,not_nonempty_iff.mp cut⟩⟩
    intro v
    exact Incidence.forest_motion (Graph.root p) (Graph.connected p)
      (by simpa only [← Nat.card_eq_fintype_card] using whenWhole w)
      Graph.owner D.motion _ v (position d a)

#print axioms actual_wing_kept
#print axioms finite_seed
end RegularJordan.OutsideContact
