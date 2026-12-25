import CurvedJ3.PhysicalCoordinates

/-! # Local flatness of the *actual* seam-after-motion map
For two states with the same tag and owner, the spatial coordinate is
carried by one of the original isometries. At any nonsingular successor,
the entire target carrier and the terminal type are locally fixed. -/
set_option autoImplicit false
noncomputable section
namespace RegularPolygonJordan.Dynamics
open Set CurvedDudeney Straight Function Coordinates
open scoped Classical
variable {X Y : Set Plane} {D : Dissection X Y 3}

def motionAt (D : Dissection X Y 3) : Bool → Fin 3 → Plane ≃ᵢ Plane
  | false,i => D.motion i
  | true,i => (D.motion i).symm

theorem moveSelected (d : System D) (b : Bool) (i : Fin 3) (x : Plane)
    (h : SelectedThrough (frontier (piece D b i)) d.lengths x) :
    SelectedThrough (frontier (piece D (!b) i)) d.lengths (motionAt D b i x) := by
  cases b
  · exact (motionThrough d i x).mp h
  · exact (motionThrough d i _).mpr (by simpa [motionAt] using h)

theorem congruence_mk (d : System D) (b : Bool) (i : Fin 3) (x : Plane)
    (h : SelectedThrough (frontier (piece D b i)) d.lengths x) :
    congruence d ⟨(b,i,x),h⟩ = ⟨(!b,i,motionAt D b i x),moveSelected d b i x h⟩ := by
  cases b <;> rfl

theorem F_point (d : System D) (u : State d) :
    (F d u).1.2.2 = motionAt D u.1.1 u.1.2.1 u.1.2.2 := by
  obtain ⟨⟨b,i,x⟩,h⟩ := u
  cases b <;> rfl

theorem F_spatial_dist (d : System D) {u v : State d}
    (hb : u.1.1 = v.1.1) (hi : u.1.2.1 = v.1.2.1) :
    dist (F d u).1.2.2 (F d v).1.2.2 = dist u.1.2.2 v.1.2.2 := by
  rw [F_point,F_point,hb,hi,(motionAt D v.1.1 v.1.2.1).dist_eq]

theorem seam_chart_local (d : System D) (b : Bool) (i : Fin 3) (x : Plane)
    (sx : SelectedThrough (frontier (piece D b i)) d.lengths x) (hn : x ∉ Physical.sites (d.cuts b)) :
    ∃ U : Set Plane, IsOpen U ∧ x ∈ U ∧ ∀ y (sy : SelectedThrough (frontier (piece D b i)) d.lengths y), y ∈ U →
      chartOf d (seam d ⟨(b,i,y),sy⟩) = chartOf d (seam d ⟨(b,i,x),sx⟩) ∧
        (seam d ⟨(b,i,y),sy⟩ ∈ exterior d ↔ seam d ⟨(b,i,x),sx⟩ ∈ exterior d) := by
  let u : State d := ⟨(b,i,x),sx⟩
  let j := (seam d u).1.2.1
  have tx : SelectedThrough (frontier (piece D b j)) d.lengths x := (seam d u).2
  obtain ⟨U,hU,hxU,hlabel⟩ := local_seam d b i x sx hn
  obtain ⟨V,hV,hxV,hcar⟩ := local_carrier d b j x tx
  refine ⟨U ∩ V,hU.inter hV,⟨hxU,hxV⟩,?_⟩
  intro y sy hy
  let v : State d := ⟨(b,i,y),sy⟩
  obtain ⟨hj,hr,_⟩ := hlabel y sy hy.1
  change (seam d v).1.2.1 = j at hj
  have hy' : SelectedThrough (frontier (piece D b (seam d v).1.2.1)) d.lengths y := (seam d v).2
  have ty : SelectedThrough (frontier (piece D b j)) d.lengths y := hj ▸ hy'
  have hv : seam d v = (⟨(b,j,y),ty⟩ : State d) :=
    Subtype.ext (Prod.ext rfl (Prod.ext hj rfl))
  have hu : seam d u = (⟨(b,j,x),tx⟩ : State d) := rfl
  refine ⟨?_,hr⟩
  change chartOf d (seam d v) = chartOf d (seam d u)
  apply Subtype.ext
  refine Prod.ext rfl (Prod.ext hj ?_)
  change carrier d (seam d v) = carrier d (seam d u)
  rw [hv,hu]
  exact hcar y ty hy.2

theorem actual_step_local (d : System D) (u : State d) (hn : F d u ∉ singular d) :
    ∃ U : Set Plane, IsOpen U ∧ u.1.2.2 ∈ U ∧ ∀ v : State d,
      v.1.1 = u.1.1 → v.1.2.1 = u.1.2.1 → v.1.2.2 ∈ U →
        chartOf d (F d v) = chartOf d (F d u) ∧ (F d v ∈ exterior d ↔ F d u ∈ exterior d) := by
  obtain ⟨⟨b,i,x⟩,sx⟩ := u
  let M := motionAt D b i
  have hsite : M x ∉ Physical.sites (d.cuts (!b)) := by
    intro hs
    apply hn
    change seam d (congruence d ⟨(b,i,x),sx⟩) ∈ singular d
    rw [congruence_mk]
    exact hs
  obtain ⟨V,hV,hxV,hnear⟩ := seam_chart_local d (!b) i (M x) (moveSelected d b i x sx) hsite
  refine ⟨M ⁻¹' V,hV.preimage M.continuous,hxV,?_⟩
  rintro ⟨⟨c,j,y⟩,sy⟩ hb hi hy
  change c = b at hb
  change j = i at hi
  subst c; subst j
  simpa only [F,comp_apply,congruence_mk] using hnear (M y) (moveSelected d b i y sy) hy

#print axioms actual_step_local
end RegularPolygonJordan.Dynamics
