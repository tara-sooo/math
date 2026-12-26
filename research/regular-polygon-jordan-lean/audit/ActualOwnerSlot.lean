import audit.OwnerCircle
import RegularJordan.ActualMotion

/-! Return the *same* `Pieces d` slot that the physical motions and the
subsequent component proof use. No second choice of a CutOwner or identification
between numberings is made. -/
namespace CurvedJ3.AuditOwnerCircle
open Set CurvedDudeney RegularPolygonJordan RegularPolygonJordan.Dynamics RegularJordan.ActualSlots
open scoped Classical

theorem actual_same_owner_slot {X Y : Set Plane} {D : Dissection X Y 3}
    (d : System D) (i : Fin 3) (tag : Visit d→Bool)
    (one : ∃ j : Index d i,tag j.1=false) (two : ∃ k : Index d i,tag k.1=true) :
    ∃ p : Pieces d, ∃ j k : Visit d, p.1=j.owner ∧ p.1=k.owner ∧
      (support d p ∩ j.middle).Nonempty ∧ (support d p ∩ k.middle).Nonempty ∧
      tag j=false ∧ tag k=true := by
  classical
  obtain ⟨am,_,sub,apart⟩ := Visit.family d i
  have conn := (Alpha.jordanCurve_iff_upstream.mp (Alpha.jordanPieceTopology _ (D.jordan i)).2.2.2.2).isConnected.isPreconnected
  obtain ⟨z,j,k,tj,tk,hj,hk,_⟩ :=
    same_slot_two_tags (C:=frontier (D.pieces i)) (mid d i) (l d i) (r d i)
      (parts d i).part conn (fun a => (am a).isArc.isClosed)
      (fun a => (am a).left_mem) sub apart (parts d i).closed (parts d i).apart
      (parts d i).cover (fun j => tag j.val) one two
  exact ⟨⟨i,z⟩,j.val,k.val,j.property.symm,k.property.symm,hj,hk,tj,tk⟩

#print axioms actual_same_owner_slot
end CurvedJ3.AuditOwnerCircle
