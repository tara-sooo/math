import RegularJordan.ActualIncidenceGraph

/-! The finite branch is needed only for a component that contains a
genuine seed. Never assume that unrelated material paths can be
lifted to a real point, and never combine graphs from different
components when taking the rank. -/
set_option autoImplicit false
noncomputable section
namespace RegularJordan.ActualSlots.Graph
open CurvedDudeney RegularPolygonJordan Set Relation Incidence
open scoped Classical
variable {X Y : Set Plane} {D : Dissection X Y 3} {d : Dynamics.System D}

def finiteAt (a : State d) : Prop :=
  ∀ v : Vertex a.slot, (range (fun w : Path a.slot (whereAt a.slot a .refl) v =>
    w.place owner D.motion (position d a))).Finite

theorem finite_seed_saturation (S : Set (State d)) (fs : S.Finite)
    (fin : ∀ a∈S, finiteAt a) :
    (SlotMotion.saturation (label d) D.motion (support d) S).Finite := by
  classical
  letI : Fintype S := fs.fintype
  let loc (a : S) := ⋃ v : Vertex a.val.slot,
    range (fun w : Path a.val.slot (whereAt a.val.slot a.val .refl) v =>
      w.place owner D.motion (position d a.val))
  have hl (a : S) : (loc a).Finite := finite_iUnion (fin a.val a.2)
  let vals := ⋃ a : S, loc a
  have fv : vals.Finite := finite_iUnion hl
  let code (u : State d) := ((u.level,u.slot),position d u)
  have inj : Function.Injective code := by
    rintro ⟨b,q,x,hx⟩ ⟨c,r,y,hy⟩ e
    have s := Prod.mk.inj e
    obtain ⟨bc,qr⟩ := Prod.mk.inj s.1
    change b=c at bc; change q=r at qr
    subst c; subst r
    have xy := (SlotMotion.mapAt (label d) D.motion b q).injective s.2
    change x=y at xy
    subst y; rfl
  apply (((finite_univ (α:=Bool×Pieces d)).prod fv).preimage inj.injOn).subset
  rintro c ⟨a,ha,path⟩
  obtain ⟨w,hw⟩ := project (p:=a.slot) (a:=a) .refl path
  exact ⟨mem_univ _,mem_iUnion.mpr ⟨⟨a,ha⟩,mem_iUnion.mpr ⟨_,w,hw⟩⟩⟩

#print axioms finite_seed_saturation
end RegularJordan.ActualSlots.Graph
