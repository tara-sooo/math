import RegularJordan.CollarFlags
import RegularJordan.ActualHorizontalEuler
import RegularJordan.ActualCapFull

/-! Translate one directionally oriented inventory of the *real trim
ends* into the angle congruence. The two tags use the same numbered
material rectangles. A reflected piece reverses its positive traversal;
the double reversal is precisely AngleInventory.matched_slots. -/
set_option autoImplicit false
noncomputable section
namespace RegularJordan.ActualSlots.Collar
open Set Function Module CurvedDudeney RegularPolygonJordan
open scoped Classical Real
variable {X Y : Set Plane} {D : Dissection X Y 3} {d : Dynamics.System D}
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [Fact (finrank ℝ V=2)]
variable (o : Orientation ℝ V (Fin 2)) (p : Pieces d) (b : Bool)
variable (mark : Rect.Ends p→Bool) (dir : Rect.Ends p→V)
variable (pairRect : ∀ r,mark (r,false)≠mark (r,true))
variable (pairCut : ∀ k,mark ((chart p b).symm (k,false))≠mark ((chart p b).symm (k,true)))
def onRect (v : Bool) (r : Rect.Selected p) := dir ((pickSide mark pairRect v).symm r).val

omit [NormedAddCommGroup V] [InnerProductSpace ℝ V] [Fact (finrank ℝ V = 2)] in
theorem at_occ (v : Bool) (k : Groups p b) :
    onRect p mark dir pairRect v (atRect p b mark pairRect pairCut v k)=dir (occ p b mark pairCut v k) := by
  let e := pickSide mark pairRect v
  let a : {z : Rect.Ends p // mark z=v} := ⟨occ p b mark pairCut v k,occ_sign p b mark pairCut v k⟩
  have h : e a=atRect p b mark pairRect pairCut v k := occ_rect p b mark pairRect pairCut v k
  change dir (e.symm _).val=dir a.val
  rw [←h,e.symm_apply_apply]

def isTip (m : Bool → Finset Plane) (full : (⋃ z : Cap.Port d b,Cap.fullClosed z)=Cap.rim d b)
    (g : Cap.Gaps p b) : Bool := decide (((Cap.gapVertices p full) g).val∈m b)

theorem tip_count (m : Bool → Finset Plane) (full : (⋃ z : Cap.Port d b,Cap.fullClosed z)=Cap.rim d b)
    [Fintype (Cap.Gaps p b)] :
    (Finset.univ.filter (fun g : Cap.Gaps p b=>isTip p b m full g)).card=Nat.card (Cap.TrueTip m p b) := by
  let e := Cap.gapVertices p full
  let J := Finset.univ.filter (fun g : Cap.Gaps p b=>isTip p b m full g)
  let equiv : ↥J ≃ Cap.TrueTip m p b :=
    { toFun := fun a=>⟨e a.val,of_decide_eq_true (Finset.mem_filter.mp a.property).2⟩
      invFun := fun a=>⟨e.symm a.val,Finset.mem_filter.mpr ⟨Finset.mem_univ _,by
        change decide ((e (e.symm a.val)).val∈m b)=true
        rw [e.apply_symm_apply]
        exact decide_eq_true a.property⟩⟩
      left_inv := fun _=>Subtype.ext (e.symm_apply_apply _)
      right_inv := fun _=>Subtype.ext (e.apply_symm_apply _) }
  exact (show J.card=Nat.card ↥J by rw [Nat.card_eq_fintype_card,Fintype.card_coe]).trans (Nat.card_congr equiv)

theorem sum_level [Fintype (Rect.Selected p)] [Fintype (Rect.Interior p b)] [Fintype (Cap.Gaps p b)]
    (m : Bool→Finset Plane) (full : (⋃ z : Cap.Port d b,Cap.fullClosed z)=Cap.rim d b)
    (delta : Real.Angle) (anchor : V) (nz : anchor≠0) (allnz : ∀ z,dir z≠0)
    (inside : ∀ i,dir (occ p b mark pairCut false (.inl i))= -dir (occ p b mark pairCut true (.inl i)))
    (rim : ∀ g,o.oangle (dir (occ p b mark pairCut true (.inr g))) (dir (occ p b mark pairCut false (.inr g))) =
       if isTip p b m full g then delta else 0) :
    (∑ r : Rect.Selected p,o.oangle (onRect p mark dir pairRect true r) (onRect p mark dir pairRect false r))=
      Nat.card (Rect.Interior p b) • (π:Real.Angle)+Nat.card (Cap.TrueTip m p b) • delta := by
  have h := EndpointAngles.angle_at_ends o (onRect p mark dir pairRect true) (onRect p mark dir pairRect false)
    (fun _=>allnz _) (fun _=>allnz _) (atRect p b mark pairRect pairCut true) (atRect p b mark pairRect pairCut false)
    anchor nz (isTip p b m full) delta
    (fun i=>by simpa only [at_occ] using inside i)
    (fun g=>by simpa only [at_occ] using rim g)
  rwa [tip_count p b m full,←Nat.card_eq_fintype_card] at h

#print axioms at_occ
#print axioms tip_count
#print axioms sum_level
end RegularJordan.ActualSlots.Collar
