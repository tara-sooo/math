import RegularJordan.PolyContactSaturation
import RegularJordan.ActualMotion

/-! # Lift every outside-skeleton contact path to the actual numbered slots

This is only a containment: a free walk among all slots of a complement
component is never silently treated as a geometrically legal contact. -/
noncomputable section
namespace RegularJordan.OutsideContact
open Set Relation CurvedDudeney RegularPolygonJordan RegularPolygonJordan.Dynamics
open scoped Classical
variable {X Y : Set Plane} {D : Dissection X Y 3}

def Valid (d : System D) (s : Place) : Prop :=
  s.2∈frontier (D.pieces s.1) ∧ s.2∉kept d s.1

theorem state_inside (d : System D) (u : Dynamics.State d) :
    (intrinsic d u).2∈kept d (intrinsic d u).1 := by
  obtain ⟨⟨b,i,x⟩,h⟩ := u
  cases b
  · obtain ⟨A,hA,hL,hu⟩ := h
    exact ⟨A,hA,hL,hu.mem⟩
  · have h' := (motionThrough d i ((D.motion i).symm x)).mpr (by simpa using h)
    obtain ⟨A,hA,hL,hu⟩ := h'
    exact ⟨A,hA,hL,hu.mem⟩

theorem visit_inside (d : System D) (v : Visit d) : v.middle⊆kept d v.owner := by
  rintro _ ⟨t,ht,rfl⟩
  obtain ⟨p,_,_,_,_,eq⟩ := v.actual (v.1.trim.2 ht)
  have h := state_inside d ((F d)^[v.2.val] p)
  rw [eq] at h
  exact h

theorem outside_survives (d : System D) {s : Place} (h : Valid d s) :
    s.2∈ActualSlots.remaining d s.1 := by
  refine ⟨h.1,?_⟩
  intro hx
  obtain ⟨j,hj⟩ := mem_iUnion.mp hx
  have he := visit_inside d j.val hj.1
  exact h.2 (congrArg (fun i => kept d i) j.property ▸ he)

def lift (d : System D) (t : Bool) (s : Place) (h : Valid d s) : ActualSlots.State d :=
  let ex := ((ActualSlots.unique_piece d s.1 s.2).mp (outside_survives d h)).exists
  ⟨t,⟨s.1,ex.choose⟩,s.2,ex.choose_spec⟩

theorem lift_position (d : System D) (t : Bool) (s : Place) (h : Valid d s) :
    ActualSlots.position d (lift d t s h)=view D t s.1 s.2 := by cases t <;> rfl

theorem lift_one (d : System D) {p q : Place} (h : step d p q) :
    ReflTransGen (ActualSlots.Move d)
      (lift d false p ⟨h.2.1,h.2.2.1⟩) (lift d false q ⟨h.2.2.2.1,h.2.2.2.2.1⟩) := by
  have hp : Valid d p := ⟨h.2.1,h.2.2.1⟩
  have hq : Valid d q := ⟨h.2.2.2.1,h.2.2.2.2.1⟩
  obtain ⟨t,e⟩ := h.2.2.2.2.2
  have m : ActualSlots.Move d (lift d t p hp) (lift d t q hq) :=
    SlotMotion.Move.contact rfl ((lift_position d t p hp).trans (e.trans (lift_position d t q hq).symm))
  cases t
  · exact .single m
  · exact ((ReflTransGen.single (SlotMotion.Move.forward _ _ _)).tail m).tail
      (SlotMotion.Move.back _ _ _)

theorem lift_walk (d : System D) {p q : Place} (hp : Valid d p) (w : ReflTransGen (step d) p q) :
    ∃ hq : Valid d q,ReflTransGen (ActualSlots.Move d) (lift d false p hp) (lift d false q hq) := by
  induction w with
  | refl => exact ⟨hp,.refl⟩
  | tail _ e ih =>
    obtain ⟨_,w⟩ := ih
    exact ⟨⟨e.2.2.2.1,e.2.2.2.2.1⟩,w.trans (lift_one d e)⟩

theorem finite_seeds (d : System D) (m : Bool→Finset Plane) : {s : Place | seed d m s}.Finite := by
  let M := ⋃ i : Fin 3, ⋃ t : Bool, (view D t i) ⁻¹' marks d m t
  have fM : M.Finite := finite_iUnion fun i => finite_iUnion fun t =>
    (((Physical.sites (d.cuts t)).finite_toSet.union (m t).finite_toSet).preimage (view D t i).injective.injOn)
  apply ((finite_univ : (univ : Set (Fin 3)).Finite).prod fM).subset
  rintro ⟨i,x⟩ ⟨_,_,t,hm⟩
  exact ⟨mem_univ _,mem_iUnion.mpr ⟨i,mem_iUnion.mpr ⟨t,hm⟩⟩⟩

def slotSeeds (d : System D) (m : Bool→Finset Plane) : Set (ActualSlots.State d) :=
  range (fun p : {p : Place // seed d m p} => lift d false p.val ⟨p.property.1,p.property.2.1⟩)

theorem finite_slotSeeds (d : System D) (m : Bool→Finset Plane) : (slotSeeds d m).Finite := by
  letI : Fintype {p : Place // seed d m p} := (finite_seeds d m).fintype
  exact finite_range _

theorem finite_bad_of_slot_saturation (d : System D) (m : Bool→Finset Plane)
    (finite_sat : (SlotMotion.saturation (ActualSlots.label d) D.motion (ActualSlots.support d)
      (slotSeeds d m)).Finite) (i : Fin 3) : (bad d m i).Finite := by
  apply (finite_sat.image (fun p => p.intrinsic)).subset
  rintro x ⟨s,hs,w⟩
  obtain ⟨hq,walk⟩ := lift_walk d ⟨hs.1,hs.2.1⟩ w
  exact ⟨lift d false (i,x) hq,⟨_,⟨⟨s,hs⟩,rfl⟩,walk⟩,rfl⟩

end RegularJordan.OutsideContact
#print axioms RegularJordan.OutsideContact.lift_walk
#print axioms RegularJordan.OutsideContact.finite_bad_of_slot_saturation
#print axioms RegularJordan.OutsideContact.finite_slotSeeds
