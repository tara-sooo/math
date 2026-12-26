import RegularJordan.CollarSum
import RegularJordan.CollarMotion

/-! The switch of entry and exit when an original piece reflects is
derived from each numbered material end.  Different rectangles of the
same owner, or repeated occurrences of one motion, are harmless. -/
set_option autoImplicit false
noncomputable section
namespace RegularJordan.ActualSlots.Collar
open Set CurvedDudeney RegularPolygonJordan RegularPolygonJordan.Dynamics
open JordanDissection.PolygonalCoordinates PolygonDissection
open scoped Classical
variable {X Y : Set Plane} {D : Dissection X Y 3} {d : System D}
variable (p : Pieces d)
def movedAlong (source : Visit d→Bool) (v : Visit d) :=
    if LeafRigidOrientation.orientation (rigid (D.motion v.owner))=1 then source v else !source v
theorem moved_end (source : Visit d→Bool) (z : Rect.Ends p) :
    enter (movedAlong source) p z=
      if LeafRigidOrientation.orientation (rigid (D.motion z.1.val.val.1))=1
      then enter source p z else !enter source p z := by
  let v := Rect.matching d (Rect.full p z)
  have own : v.1.owner=z.1.val.val.1 := congrArg Prod.fst (Rect.actual (Rect.full p z)).choose_spec
  change decide (v.2=(if LeafRigidOrientation.orientation (rigid (D.motion v.1.owner))=1
    then source v.1 else !source v.1))=_
  rw [own]
  change decide (v.2=(if _ then source v.1 else !source v.1))=
    if _ then decide (v.2=source v.1) else !(decide (v.2=source v.1))
  by_cases h : LeafRigidOrientation.orientation (rigid (D.motion z.1.val.val.1))=1
  · simp only [h,if_true]
  · simp only [h,if_false]
    cases v.2 <;> cases source v.1 <;> rfl

theorem select_given (mark : Rect.Ends p→Bool) (dir : Rect.Ends p→ℂ)
    (pair : ∀ r,mark (r,false)≠mark (r,true)) (r : Rect.Selected p) (k e : Bool)
    (h : mark (r,e)=k) : onRect p mark dir pair k r=dir (r,e) := by
  let z : {z : Rect.Ends p // mark z=k} := ⟨(r,e),h⟩
  exact congrArg (fun x=>dir x.val) ((pickSide mark pair k).symm_apply_apply z)

theorem physical_read_transport (a : Visit d→Bool) (src dst : Rect.Ends p→ℂ)
    (sPair : ∀ r,enter a p (r,false)≠enter a p (r,true))
    (tPair : ∀ r,enter (movedAlong a) p (r,false)≠enter (movedAlong a) p (r,true))
    (localDir : ∀ z:Rect.Ends p, let f := D.motion z.1.val.val.1
      dst z=if LeafRigidOrientation.orientation (rigid f)=1 then CollarMotion.linear f (src z)
        else -(CollarMotion.linear f (src z))) (r : Rect.Selected p) :
    let s := onRect p (enter a p) src sPair
    let t := onRect p (enter (movedAlong a) p) dst tPair
    let F := CollarMotion.linear (D.motion r.val.val.1)
    (Orientation.map (Fin 2) F.toLinearEquiv Complex.orientation=Complex.orientation ∧
      t true r=F (s true r) ∧ t false r=F (s false r)) ∨
    (Orientation.map (Fin 2) F.toLinearEquiv Complex.orientation= -Complex.orientation ∧
      t true r= -(F (s false r)) ∧ t false r= -(F (s true r))) := by
  dsimp only
  let f := D.motion r.val.val.1
  let A := enter a p
  let B := enter (movedAlong a) p
  have take (k : Bool) : ∃ e:Bool,A (r,e)=k := by
    obtain ⟨⟨⟨q,e⟩,h⟩,eq⟩ := (pickSide A sPair k).surjective r
    change q=r at eq; subst q
    exact ⟨e,h⟩
  rcases CollarMotion.original_orientation f with ⟨positive,eq⟩|⟨negative,eq⟩
  · apply Or.inl
    have one (k : Bool) : onRect p B dst tPair k r=
        CollarMotion.linear f (onRect p A src sPair k r) := by
      obtain ⟨e,he⟩ := take k
      have h : B (r,e)=k := by
        change enter (movedAlong a) p (r,e)=k
        rw [moved_end,if_pos positive]; exact he
      rw [select_given p B dst tPair _ _ _ h,select_given p A src sPair _ _ _ he]
      exact (localDir (r,e)).trans (if_pos positive)
    exact ⟨eq,one true,one false⟩
  · apply Or.inr
    have non : LeafRigidOrientation.orientation (rigid f)≠1 := by linarith
    have one (k : Bool) : onRect p B dst tPair k r=
        -(CollarMotion.linear f (onRect p A src sPair (!k) r)) := by
      obtain ⟨e,he⟩ := take (!k)
      have h : B (r,e)=k := by
        rw [show B (r,e)=enter (movedAlong a) p (r,e) from rfl,moved_end,if_neg non]
        change (!(A (r,e)))=k
        rw [he,Bool.not_not]
      rw [select_given p B dst tPair _ _ _ h,select_given p A src sPair _ _ _ he]
      exact (localDir (r,e)).trans (if_neg non)
    exact ⟨eq,one true,one false⟩

#print axioms moved_end
#print axioms physical_read_transport
end RegularJordan.ActualSlots.Collar
