import CurvedJ3.PhysicalDynamics

/-! # Genuine local one-step charts on the physical straight skeleton -/
set_option autoImplicit false
noncomputable section
namespace RegularPolygonJordan.Dynamics
open Set CurvedDudeney Straight Function
open scoped Classical
variable {X Y : Set Plane} {D : Dissection X Y 3}

/-- At an ordinary state, the neighboring owner is locally constant along
the current material, and exterior versus interior cannot switch without
a genuine singularity. At exterior points this follows from finite closed
coverage, not a differentiable description of the rim. -/
theorem local_seam (d : System D) (b : Bool) (i : Fin 3) (x : Plane)
    (sx : SelectedThrough (frontier (piece D b i)) d.lengths x)
    (hn : x ∉ Physical.sites (d.cuts b)) :
    ∃ U : Set Plane, IsOpen U ∧ x ∈ U ∧ ∀ y (sy : SelectedThrough (frontier (piece D b i)) d.lengths y),
      y ∈ U → (seam d ⟨(b,i,y),sy⟩).1.2.1 = (seam d ⟨(b,i,x),sx⟩).1.2.1 ∧
        (y ∈ frontier (host X Y b) ↔ x ∈ frontier (host X Y b)) ∧ y ∉ Physical.sites (d.cuts b) := by
  let u : State d := ⟨(b,i,x),sx⟩
  let T := d.cuts b
  let H := partition D b
  have hf : x ∈ frontier (piece D b i) := state_frontier d u
  have hx := (H.closed i).closure_eq.le (frontier_subset_closure hf)
  by_cases hI : x ∈ interior (host X Y b)
  · let j := (seam d u).1.2.1
    have hj := seam_spec d u
    change mateRel d b x i j at hj
    have ho : ordinary d b x := ⟨hI,hn⟩
    rw [mateRel,if_pos ho] at hj
    have only (l : Fin 3) (hl : x ∈ piece D b l) : l = i ∨ l = j := by
      by_contra! HH
      exact hn (Finset.mem_union_right _ ((Physical.mem_innerSites H T x).mpr
        ⟨hI,Physical.three_owners hj.1 HH.1.symm HH.2.symm hx hj.2.2 hl⟩))
    obtain ⟨V,hV,hxV,hvi,_,_,he⟩ := H.ordinary hI hj.1 hx hj.2.2 only
    let U := V ∩ ((Physical.sites T : Finset Plane) : Set Plane)ᶜ
    refine ⟨U,hV.inter (Physical.sites T).finite_toSet.isClosed.isOpen_compl,⟨hxV,hn⟩,?_⟩
    intro y sy hy
    let v : State d := ⟨(b,i,y),sy⟩
    have hf' : y ∈ frontier (piece D b i) := state_frontier d v
    have hfy := (he.le ⟨hf',hy.1⟩).1
    have hio : ordinary d b y := ⟨hvi hy.1,hy.2⟩
    have hyj : mateRel d b y i j := by
      rw [mateRel,if_pos hio]
      exact ⟨hj.1,(H.closed i).closure_eq.le hf'.1,(H.closed j).closure_eq.le hfy.1⟩
    exact ⟨(mate_exists d v).unique (seam_spec d v) hyj,
      iff_of_false (fun hr => hr.2 hio.1) (fun hr => hr.2 hI),hy.2⟩
  · have hr : x ∈ frontier (host X Y b) := ⟨subset_closure (H.subset_host i hx),hI⟩
    have only (j : Fin 3) (hj : j ≠ i) : x ∉ piece D b j := by
      intro h
      exact hn (Finset.mem_union_left _ ((Physical.mem_rimSites H T x).mpr
        ⟨hr,Physical.two_le_owners hj h hx⟩))
    let U := ⋂ j : {j : Fin 3 // j ≠ i}, (piece D b j.1)ᶜ
    have hu : IsOpen U := isOpen_iInter_of_finite fun j => (H.closed j.1).isOpen_compl
    refine ⟨U,hu,mem_iInter.mpr (fun j => only j j.2),?_⟩
    intro y sy hy
    let v : State d := ⟨(b,i,y),sy⟩
    have hf' : y ∈ frontier (piece D b i) := state_frontier d v
    have hiy : y ∉ interior (host X Y b) := by
      intro hin
      obtain ⟨j,hj,hyp⟩ := H.other_owner hf' hin
      exact mem_iInter.mp hy ⟨j,hj⟩ hyp
    have hyr : y ∈ frontier (host X Y b) :=
      ⟨subset_closure (H.subset_host i ((H.closed i).closure_eq.le hf'.1)),hiy⟩
    have fv := (fixed_iff_terminal d v).2 (Or.inl hyr)
    have fu := (fixed_iff_terminal d u).2 (Or.inl hr)
    refine ⟨?_,iff_of_true hyr hr,?_⟩
    · change (seam d v).1.2.1 = (seam d u).1.2.1
      rw [fv,fu]
    · intro hh
      exact hiy ((Physical.mem_innerSites H T y).mp (singular_is_inner d (u:=v) hh)).1

/-- The carrier represented by an actual state is uniquely determined by
its owner and spatial point. -/
def carrier (d : System D) (u : State d) : Set Plane := u.2.choose
theorem carrier_spec (d : System D) (u : State d) :
    MaximalIn (frontier (piece D u.1.1 u.1.2.1)) (carrier d u) ∧
    Metric.diam (carrier d u) ∈ d.lengths ∧ Through (carrier d u) u.1.2.2 := u.2.choose_spec

/-- Along one boundary circle the actual containing carrier cannot change
locally at any straight-through state, not even if other marked carriers
end nearby. -/
theorem local_carrier (d : System D) (b : Bool) (i : Fin 3) (x : Plane)
    (sx : SelectedThrough (frontier (piece D b i)) d.lengths x) :
    ∃ U : Set Plane, IsOpen U ∧ x ∈ U ∧ ∀ y (sy : SelectedThrough (frontier (piece D b i)) d.lengths y),
      y ∈ U → carrier d ⟨(b,i,y),sy⟩ = carrier d ⟨(b,i,x),sx⟩ := by
  let u : State d := ⟨(b,i,x),sx⟩
  let c := carrier d u
  have h := carrier_spec d u
  obtain ⟨p,q,hpq,hA,hx,hxp,hxq⟩ := h.2.2
  let a := Beta.segmentArc p q hpq
  have he : a.carrier = segment ℝ p q := Beta.segmentArc_carrier _ _ _
  have h0 : a.start = p := Beta.segmentArc_start _ _ _
  have h1 : a.finish = q := Beta.segmentArc_finish _ _ _
  have hc := (Alpha.jordanPieceTopology _ ((partition D b).jordan i)).2.2.2.2
  obtain ⟨U,hU,hrel⟩ := arcOpen_in_curve a hc (he.le.trans (hA.trans h.1.2.1))
  have hx' : x ∈ Beta.arcOpen a := by
    refine ⟨he.ge hx,?_⟩
    rw [h0,h1]
    simpa only [mem_insert_iff,mem_singleton_iff,not_or] using And.intro hxp hxq
  refine ⟨U,hU,(hrel.ge hx').2,?_⟩
  intro y sy hy
  let v : State d := ⟨(b,i,y),sy⟩
  have hf : y ∈ frontier (piece D b i) := state_frontier d v
  have hh := hrel.le ⟨hf,hy⟩
  have hn := hh.2
  rw [h0,h1] at hn
  have hne : y ≠ p ∧ y ≠ q := by simpa only [mem_insert_iff,mem_singleton_iff,not_or] using hn
  have hyc : Through c y := ⟨p,q,hpq,hA,he.le hh.1,hne.1,hne.2⟩
  have hv := carrier_spec d v
  exact (unique_maximal_of_through hc h.1 hv.1 hyc hv.2.2.mem).symm

#print axioms local_seam
#print axioms local_carrier
end RegularPolygonJordan.Dynamics
