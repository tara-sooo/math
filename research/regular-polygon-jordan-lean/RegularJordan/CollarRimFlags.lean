import RegularJordan.CollarRoute
import RegularJordan.ActualCapFull

/-! Actual cap-side flags of a material rectangle. A fixed seam occurrence
has to be the first or last visit of its own return band. Its entire
positive real parameter therefore agrees with the old cap interval,
including its trim and its outermost endpoints. -/
set_option autoImplicit false
noncomputable section
namespace RegularJordan.ActualSlots.Collar.RouteRead
open Set Function CurvedDudeney RegularPolygonJordan RegularPolygonJordan.Dynamics
open scoped Classical
variable {X Y : Set Plane} {D : Dissection X Y 3} {d : System D}

theorem unique_stage {B : Band d} {j k : Fin B.route.time} {e b : Bool} (h : j.val+1=k.val)
    (hb : Visit.tag (⟨B,k⟩ : Visit d)=b) :
    Flags.mate (Flags.occurrences d b ((⟨B,j⟩ : Visit d),e)) ≠
      Flags.occurrences d b ((⟨B,j⟩ : Visit d),e) ∧
    Flags.mate (Flags.occurrences d b ((⟨B,k⟩ : Visit d),e)) ≠
      Flags.occurrences d b ((⟨B,k⟩ : Visit d),e) := by
  let left := Flags.occurrences d b ((⟨B,j⟩ : Visit d),e)
  let right := Flags.occurrences d b ((⟨B,k⟩ : Visit d),e)
  have ne : left≠right := by
    intro eq
    have q := congrArg (fun z : Visit d × Bool=>z.1.2.val) ((Flags.occurrences d b).injective eq)
    change j.val=k.val at q
    omega
  have mate : Flags.mate left=right := successive h e b hb
  exact ⟨fun eq=>ne (eq.symm.trans mate),
    fun eq=>ne ((Flags.mate_twice left).symm.trans ((congrArg Flags.mate mate).trans eq))⟩

theorem fixed_port (v : Visit d) (e b : Bool)
    (fixed : Flags.mate (Flags.occurrences d b (v,e)) = Flags.occurrences d b (v,e)) :
    ∃ k : Bool,CapPort.tag (v.1,k)=b ∧
      ∀ s∈closure v.1.1.1,point b v s=CapPort.point (v.1,k) s := by
  obtain ⟨B,j⟩ := v
  let v : Visit d := ⟨B,j⟩
  by_cases hb : v.tag=b
  · have zero : j.val=0 := by
      by_contra nz
      let k : Fin B.route.time := ⟨j.val-1,by have := j.isLt; omega⟩
      have eq : k.val+1=j.val := by dsimp [k]; omega
      exact (unique_stage (e:=e) eq hb).2 fixed
    have eq : j.castSucc=(0 : Fin (B.route.time+1)) := Fin.ext zero
    have tg : v.tag=CapPort.tag (B,false) := congrArg (fun k=>(B.route.chart k).val.1) eq
    refine ⟨false,tg.symm.trans hb,fun s _=>?_⟩
    exact (congrArg (fun k=>point k v s) hb.symm).trans
      ((pre_point v s).trans (congrArg (fun k=>B.route.point k s) eq))
  · have ht : (!v.tag) = b := by cases h : v.tag <;> cases b <;> simp_all
    have last : j.val+1=B.route.time := by
      by_contra nz
      let k : Fin B.route.time := ⟨j.val+1,by have := j.isLt; omega⟩
      have hb' : Visit.tag (⟨B,k⟩ : Visit d)=b := (MaterialRoute.tag_next B j).trans ht
      exact (unique_stage (j:=j) (k:=k) (e:=e) rfl hb').1 fixed
    have eq : j.succ=Fin.last B.route.time := Fin.ext last
    obtain t := (MaterialRoute.tag_next B j).symm.trans
      (congrArg (fun k=>(B.route.chart k).val.1) eq)
    refine ⟨true,t.symm.trans ht,fun s hs=>?_⟩
    exact (congrArg (fun k=>point k v s) ht.symm).trans
      ((post_point v hs).trans (congrArg (fun k=>B.route.point k s) eq))

end RegularJordan.ActualSlots.Collar.RouteRead

namespace RegularJordan.ActualSlots.Collar
open Set Function CurvedDudeney RegularPolygonJordan RegularPolygonJordan.Dynamics
open scoped Classical
variable {X Y : Set Plane} {D : Dissection X Y 3} {d : System D}
variable (p : Pieces d) (b : Bool) (full : (⋃ z : Cap.Port d b,Cap.fullClosed z)=Cap.rim d b)
variable (g : Cap.Gaps p b) (u : Bool)
abbrev rimFlag := (chart p b).symm (Sum.inr g,u)
abbrev here := Rect.matching d (Rect.full p (rimFlag p b g u))
theorem flag_of_gap :
    let f := here p b g u
    ∃ k : Bool,∃ h : CapPort.tag (f.1.1,k)=b,
      let A : Cap.WingIndex d b := (⟨(f.1.1,k),h⟩,f.2)
      (∀ s∈closure f.1.1.1.1,RouteRead.point b f.1 s=CapPort.point (f.1.1,k) s) ∧
      Cap.trimTip A=Cap.flag g.val u ∧ Cap.adjacent A=g.val ∧
      Cap.center A=(Cap.gapVertices p full g).val := by
  let z := rimFlag p b g u
  let f := here p b g u
  have pos : Flags.pos (Flags.occurrences d b f)=Cap.flag g.val u :=
    (Rect.read_pos p b z).trans (at_gap p b g u)
  have isOuter : Flags.pos (Flags.occurrences d b f)∈frontier (Dynamics.host X Y b) := by
    rw [pos]
    exact (Cap.arc_sub g.val (Cap.flag_mem _ _).1).1
  obtain ⟨k,hk,cov⟩ := RouteRead.fixed_port f.1 f.2 b ((Flags.fixed _).mpr isOuter)
  let A : Cap.WingIndex d b := (⟨(f.1.1,k),hk⟩,f.2)
  have eq : Cap.trimTip A=Cap.flag g.val u :=
    (cov _ (subset_closure (Flags.inside _ _))).symm.trans ((RouteRead.as_placed _ _ _).symm.trans pos)
  have hg : Cap.adjacent A=g.val :=
    (Cap.at_mark (Cap.trimTip_marked A)).unique (Cap.trimTip_adjacent A)
      (eq.symm ▸ (Cap.flag_mem g.val u).1)
  refine ⟨k,hk,cov,eq,hg,?_⟩
  exact (Cap.adjacent_ends full A).2.2.symm.trans (congrArg (Cap.vertexOf full) hg)

#print axioms flag_of_gap
end RegularJordan.ActualSlots.Collar
