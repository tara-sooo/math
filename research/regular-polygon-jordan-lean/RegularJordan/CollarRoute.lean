import RegularJordan.ActualMaterialRoute
import RegularJordan.CollarLocation

/-! At an ordinary internal cut the two old visits not only have opposite
material interiors; their *increasing real parameter* runs the same way
on the two strips. This is read from the order of the actual return
route rather than an assumed orientation for the drawing. -/
set_option autoImplicit false
noncomputable section
namespace RegularJordan.ActualSlots.Collar.RouteRead
open Set Function CurvedDudeney RegularPolygonJordan RegularPolygonJordan.Dynamics
open scoped Classical
variable {X Y : Set Plane} {D : Dissection X Y 3} {d : System D}
abbrev point (b : Bool) (v : Visit d) (s : ℝ) :=
  (if b then D.motion v.owner else IsometryEquiv.refl Plane) (v.coord s)

theorem pre_point (v : Visit d) (s : ℝ) : point v.tag v s=v.1.route.point v.2.castSucc s := by
  unfold point Visit.coord
  change (if v.tag then D.motion v.owner else _)
    (pull D v.tag v.owner (v.1.route.point v.2.castSucc s))=_
  cases h : v.tag
  · rfl
  · exact (D.motion v.owner).apply_symm_apply _

theorem post_point (v : Visit d) {s : ℝ} (hs : s∈closure v.1.1.1) :
    point (!v.tag) v s=v.1.route.point v.2.succ s := by
  rw [v.1.route.motion_on_closure v.2 hs]
  change (if !v.tag then D.motion v.owner else IsometryEquiv.refl Plane)
    (pull D v.tag v.owner (v.1.route.point v.2.castSucc s))=
    motionAt D v.tag v.owner (v.1.route.point v.2.castSucc s)
  cases h : v.tag <;> rfl

theorem as_placed (v : Visit d) (j : Bool) (b : Bool) :
    Flags.pos (Flags.occurrences d b (v,j))=point b v (Flags.time v.1 j) := by
  let a := Flags.occurrences d b (v,j)
  have hk : intrinsic d a.val=Flags.key (v,j) := (Flags.at_tag (v,j) b).choose_spec.2
  have h := a.property.1
  rw [intrinsic_formula,h] at hk
  have own : a.val.1.2.1=v.owner := congrArg Prod.fst hk
  have pos : pull D b a.val.1.2.1 a.val.1.2.2=v.coord (Flags.time v.1 j) := congrArg Prod.snd hk
  rw [own] at pos
  change a.val.1.2.2=_
  cases b
  · exact pos
  · exact ((D.motion v.owner).apply_symm_apply _).symm.trans (congrArg (D.motion v.owner) pos)

theorem tag_after (s : Dynamics.State d) : (congruence d s).val.1= !s.val.1 := by
  obtain ⟨⟨b,i,x⟩,h⟩ := s
  cases b <;> rfl

theorem iteration (B : Band d) (j : Fin B.route.time) {x : Dynamics.State d}
    {t : ℝ} (ht : t∈B.val.val) (ex : encode d x=t) :
    let v : Visit d := ⟨B,j⟩
    ((F d)^[j.val] x).val.1=v.tag ∧
    intrinsic d ((F d)^[j.val] x)=(v.owner,v.coord t) := by
  let v : Visit d := ⟨B,j⟩
  obtain ⟨p,_,_,ep,_,hp⟩ := v.actual ht
  have px := encode_injective d (ep.trans ex.symm)
  subst p
  refine ⟨?_,hp⟩
  obtain ⟨u,eu,_,tu,_,_⟩ := B.route.lifting j.castSucc ht
  have eu' : (F d)^[j.val] x=u := by
    apply encode_injective d
    rw [←Conjugacy.iterates (encode d) (realF_encode d),ex,eu]
    rfl
  exact (congrArg (fun y : Dynamics.State d => y.val.1) eu').trans tu

theorem occ_eq {v : Visit d} {e b : Bool} {s : Dynamics.State d} (ht : s.val.1=b)
    (hk : intrinsic d s=Flags.key (v,e)) :
    (Flags.occurrences d b (v,e)).val=s :=
  intrinsic_same_tag d _ _ ((Flags.at_tag (v,e) b).choose_spec.1.trans ht.symm)
    ((Flags.at_tag (v,e) b).choose_spec.2.trans hk.symm)

theorem successive {B : Band d} {j k : Fin B.route.time} (h : j.val+1=k.val) (e b : Bool)
    (hb : Visit.tag (⟨B,k⟩ : Visit d)=b) :
    Flags.mate (Flags.occurrences d b ((⟨B,j⟩ : Visit d),e)) =
      Flags.occurrences d b ((⟨B,k⟩ : Visit d),e) := by
  let v : Visit d := ⟨B,j⟩
  let w : Visit d := ⟨B,k⟩
  let t := Flags.time B e
  have ht := Flags.inside B e
  obtain ⟨x,_,_,ex,_,_⟩ := v.actual ht
  obtain ⟨th,kh⟩ := iteration B j ht ex
  obtain ⟨tk,kk⟩ := iteration B k ht ex
  have jk : j.succ=k.castSucc := Fin.ext h
  have jump : w.tag= !v.tag := (congrArg (fun k => (B.route.chart k).val.1) jk.symm).trans
    (MaterialRoute.tag_next B j)
  let u := (F d)^[j.val] x
  have left : (Flags.occurrences d b (v,e)).val=congruence d u :=
    occ_eq ((tag_after u).trans ((congrArg Bool.not th).trans (jump.symm.trans hb)))
      ((intrinsic_congruence d u).trans kh)
  have right : (Flags.occurrences d b (w,e)).val=(F d)^[k.val] x := occ_eq (tk.trans hb) kk
  apply Subtype.ext
  change seam d (Flags.occurrences d b (v,e)).val=(Flags.occurrences d b (w,e)).val
  rw [left,right,←h,iterate_succ_apply']
  rfl

theorem ends_fixed (v : Visit d) (e b : Bool)
    (h : (v.tag=b ∧ v.2.val=0) ∨ ((!v.tag)=b ∧ v.2.val+1=v.1.route.time)) :
    Flags.mate (Flags.occurrences d b (v,e))=Flags.occurrences d b (v,e) := by
  apply (Flags.fixed _).mpr
  rw [as_placed]
  rcases h with ⟨rfl,k⟩|⟨rfl,k⟩
  · rw [pre_point]
    have eq : v.2.castSucc=0 := Fin.ext k
    have htag : v.tag = CapPort.tag (v.1,false) := congrArg (fun z => (v.1.route.chart z).val.1) eq
    rw [eq,htag]
    exact CapPort.in_rim (v.1,false) (Flags.inside _ e)
  · rw [post_point v (subset_closure (Flags.inside _ e))]
    have eq : v.2.succ=Fin.last v.1.route.time := Fin.ext k
    have htag : (!v.tag) = CapPort.tag (v.1,true) := (MaterialRoute.tag_next v.1 v.2).symm.trans
      (congrArg (fun z => (v.1.route.chart z).val.1) eq)
    rw [eq,htag]
    exact CapPort.in_rim (v.1,true) (Flags.inside _ e)

set_option maxHeartbeats 800000 in
theorem same_parameter {z q : Visit d × Bool} (b : Bool)
    (different : z≠q) (matched : Flags.mate (Flags.occurrences d b z)=Flags.occurrences d b q) :
    z.1.1=q.1.1 ∧ z.2=q.2 ∧ ∀ s∈closure z.1.1.1.1, point b z.1 s=point b q.1 s := by
  obtain ⟨⟨B,j⟩,e⟩ := z
  let v : Visit d := ⟨B,j⟩
  have diff : Flags.mate (Flags.occurrences d b (v,e))≠Flags.occurrences d b (v,e) := by
    intro h; exact different ((Flags.occurrences d b).injective (h.symm.trans matched))
  have adj (j k : Fin B.route.time) (h : j.val+1=k.val) (hb : Visit.tag (⟨B,k⟩ : Visit d)=b)
      (s : ℝ) (hs : s∈closure B.val.val) :
      point b (⟨B,j⟩ : Visit d) s = point b (⟨B,k⟩ : Visit d) s := by
    have eq : j.succ=k.castSucc := Fin.ext h
    have f : b = ! Visit.tag (⟨B,j⟩ : Visit d) := hb.symm.trans
      ((congrArg (fun i=>(B.route.chart i).val.1) eq.symm).trans (MaterialRoute.tag_next B j))
    exact (congrArg (fun l => point l (⟨B,j⟩ : Visit d) s) f).trans
      ((post_point (⟨B,j⟩ : Visit d) hs).trans ((congrArg (fun i => B.route.point i s) eq).trans
        ((pre_point (⟨B,k⟩ : Visit d) s).symm.trans (congrArg (fun l => point l (⟨B,k⟩ : Visit d) s) hb))))
  by_cases hb : v.tag=b
  · have nj : j.val≠0 := fun h=>diff (ends_fixed v e b (Or.inl ⟨hb,h⟩))
    let k : Fin B.route.time := ⟨j.val-1,by have := j.isLt; omega⟩
    have h : k.val+1=j.val := by dsimp [k]; omega
    have m := successive (B:=B) h e b hb
    have rev : Flags.mate (Flags.occurrences d b (v,e))=Flags.occurrences d b ((⟨B,k⟩ : Visit d),e) :=
      (congrArg Flags.mate m).symm.trans (Flags.mate_twice _)
    have eq : q=((⟨B,k⟩ : Visit d),e) := (Flags.occurrences d b).injective (matched.symm.trans rev)
    subst q
    exact ⟨rfl,rfl,fun t ht=>(adj k j h hb t ht).symm⟩
  · have tag : (!v.tag) = b := by cases h : v.tag <;> cases b <;> simp_all
    have nj : j.val+1≠B.route.time := fun h=>diff (ends_fixed v e b (Or.inr ⟨tag,h⟩))
    let k : Fin B.route.time := ⟨j.val+1,by have := j.isLt; omega⟩
    have hb' : Visit.tag (⟨B,k⟩ : Visit d)=b := (MaterialRoute.tag_next B j).trans tag
    have m := successive (B:=B) (j:=j) (k:=k) rfl e b hb'
    have eq : q=((⟨B,k⟩ : Visit d),e) := (Flags.occurrences d b).injective (matched.symm.trans m)
    subst q
    exact ⟨rfl,rfl,adj j k rfl hb'⟩

#print axioms same_parameter
end RegularJordan.ActualSlots.Collar.RouteRead
