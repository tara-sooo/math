import RegularJordan.CollarRimFlags

/-! The two flags seen by the angular sum are exactly the two *different*
full ports incident to their real refined vertex. This is valid for both
a flat vertex and an original regular corner, and arbitrary cap traversal. -/
set_option autoImplicit false
noncomputable section
namespace RegularJordan.ActualSlots.Collar
open Set Function CurvedDudeney RegularPolygonJordan RegularPolygonJordan.Dynamics
open scoped Classical
variable {X Y : Set Plane} {D : Dissection X Y 3} {d : System D}
variable (p : Pieces d) (b : Bool) (full : (⋃ z : Cap.Port d b,Cap.fullClosed z)=Cap.rim d b)
variable (g : Cap.Gaps p b)

def wingHere (e : Bool) : Cap.WingIndex d b :=
  let f := here p b g e
  let w := flag_of_gap p b full g e
  (⟨(f.1.1,w.choose),w.choose_spec.choose⟩,f.2)

theorem wing_specs (e : Bool) :
    let z := wingHere p b full g e
    (∀ s∈closure (here p b g e).1.1.1.1,
      RouteRead.point b (here p b g e).1 s=CapPort.point z.1.val s) ∧
    Cap.trimTip z=Cap.flag g.val e ∧ Cap.adjacent z=g.val ∧
    Cap.center z=(Cap.gapVertices p full g).val :=
  (flag_of_gap p b full g e).choose_spec.choose_spec

theorem center_inj (z : Cap.Port d b) : Injective (fun e:Bool=> Cap.center (z,e)) := by
  intro i j
  cases i <;> cases j
  · exact fun _=>rfl
  · exact fun h=>(Cap.proper z h).elim
  · exact fun h=>(Cap.proper z h.symm).elim
  · exact fun _=>rfl

theorem gap_ports_distinct :
    (wingHere p b full g false).1≠(wingHere p b full g true).1 := by
  let f := wingHere p b full g
  intro eq
  have h := (wing_specs p b full g false).2.2.2.trans (wing_specs p b full g true).2.2.2.symm
  have toW {z w : Cap.WingIndex d b} (hp : z.1=w.1) (hc : Cap.center z=Cap.center w) : z=w := by
    obtain ⟨i,e⟩ := z
    obtain ⟨j,h⟩ := w
    change i=j at hp; subst j
    exact Prod.ext rfl (center_inj b i hc)
  exact Alpha.arc_start_ne_finish _ (((wing_specs p b full g false).2.1).symm.trans
    ((congrArg Cap.trimTip (toW eq h)).trans (wing_specs p b full g true).2.1))
theorem gap_ports_complete (v : Cap.Port d b) :
    (Cap.gapVertices p full g).val∈Cap.fullClosed v ↔
      v=(wingHere p b full g false).1 ∨ v=(wingHere p b full g true).1 := by
  let x := (Cap.gapVertices p full g).val
  let f := wingHere p b full g
  have inc (e : Bool) : x∈Cap.fullClosed (f e).1 := by
    have eq : Cap.center (f e) = x := (wing_specs p b full g e).2.2.2
    rw [← eq]
    exact Cap.wing_sub_full (f e) (Cap.center_mem _)
  have ne := gap_ports_distinct p b full g
  obtain ⟨i,j,ij,adj⟩ := Cap.true_degree_two full (Cap.gapVertices p full g).property.1
  constructor
  · intro hv
    rcases (adj _).mp (inc false) with L|L <;> rcases (adj _).mp (inc true) with R|R
    · exact (ne (L.trans R.symm)).elim
    · exact ((adj v).mp hv).imp (fun h=>h.trans L.symm) (fun h=>h.trans R.symm)
    · exact (((adj v).mp hv).imp (fun h=>h.trans R.symm) (fun h=>h.trans L.symm)).symm
    · exact (ne (L.trans R.symm)).elim
  · rintro (rfl|rfl)
    · exact inc false
    · exact inc true

#print axioms gap_ports_complete
end RegularJordan.ActualSlots.Collar
