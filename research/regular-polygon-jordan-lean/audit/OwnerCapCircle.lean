import audit.ActualOwnerSlot
import RegularJordan.ActualUncut

/-! The common owner and both kinds of visits are obtained from the two
actual regular host rims. A same-cap band is named by its own false/true
endpoint flag; it is not mistaken for a single occurrence. -/
set_option autoImplicit false
noncomputable section
namespace CurvedJ3.AuditOwnerCircle
open Set CurvedDudeney RegularPolygonJordan RegularPolygonJordan.Dynamics RegularJordan.ActualSlots
open scoped Classical
variable {X Y : Set Plane} {D : Dissection X Y 3} {d : System D}

private theorem visit_of_cap {b : Bool} (z : Cap.Port d b) :
    ∃ j : Index d (Cap.owner z),j.val.1=z.val.1 := by
  let t := z.1.1.lo
  have ht : t∈z.1.1.1.1 := z.1.1.trim.2 (left_mem_Icc.mpr z.1.1.trim.1.le)
  let R := z.1.1.route
  let a := CapPort.stage z.1
  obtain ⟨u,hu,_,_,_,j,hj⟩ := CapPort.state z.1 ht
  obtain ⟨w,hw,_,_,i,_⟩ := R.lifting a ht
  have eq : u=w := encode_injective d (hu.trans ((hw.trans (R.eval a ht)).symm))
  have key:=congrArg Prod.fst hj
  rw [intrinsic_formula] at key
  exact ⟨⟨⟨z.1.1,j⟩,key.symm.trans (eq ▸ i)⟩,rfl⟩

/-- No assembled surface is postulated. This is the exact API for
`Cap.mixed_at_slot`: the named surviving piece, the same two actual visits,
physical contacts and the distinct cap tags. -/
theorem actual_zero_cross_slot {m : Bool→Finset Plane} (hm : Retains d m)
    (hs : ∀ b,Cap.Sides d m b)
    (nc : ∀ B : Band d,CapPort.tag (B,false)=CapPort.tag (B,true)) :
    ∃ p : Pieces d, ∃ j k : Visit d, p.1=j.owner ∧ p.1=k.owner ∧
      (support d p ∩ j.middle).Nonempty ∧ (support d p ∩ k.middle).Nonempty ∧
      CapPort.tag (j.1,false)≠CapPort.tag (k.1,false) := by
  classical
  letI (b : Bool) : Fintype (Cap.Port d b) := Fintype.ofFinite _
  let A (b : Bool) := Finset.univ.image (Cap.owner (d:=d) (b:=b))
  have atMost (b : Bool) : (Finset.univ \ A b).card≤1 := Cap.unused_port_labels hm (hs b)
  obtain ⟨i,iS,iT⟩ := common_owner (A false) (A true) (atMost false) (atMost true)
  let tag (v : Visit d) := CapPort.tag (v.1,false)
  have ends (v : CapPort.End d) : CapPort.tag (v.1,false)=CapPort.tag v := by
    obtain ⟨B,k⟩:=v
    cases k
    · rfl
    · exact nc B
  have has (b : Bool) (ih : i∈A b) : ∃ j : Index d i,tag j.val=b := by
    obtain ⟨z,_,eq⟩ := Finset.mem_image.mp ih
    obtain ⟨j,band⟩ := visit_of_cap z
    have h : tag j.val=b := (congrArg (fun B : Band d=>CapPort.tag (B,false)) band).trans ((ends z.val).trans z.property)
    exact eq ▸ ⟨j,h⟩
  obtain ⟨p,j,k,hj,hk,cj,ck,tj,tk⟩:=actual_same_owner_slot d i tag (has false iS) (has true iT)
  refine ⟨p,j,k,hj,hk,cj,ck,?_⟩
  change tag j≠tag k
  rw [tj,tk]
  decide

#print axioms actual_zero_cross_slot
end CurvedJ3.AuditOwnerCircle
