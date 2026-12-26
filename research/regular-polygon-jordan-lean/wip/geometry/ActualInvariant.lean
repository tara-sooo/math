import RegularJordan.ActualClasses
import RegularJordan.ActualJordanEuler

/-! Choosing a different original surviving slot to name a complement
component cannot change its Euler characteristic. The proof goes through
the actual rim gaps and actual occupied multisites; no comparison between
arbitrary independently chosen subdivisions is needed. -/
set_option autoImplicit false
noncomputable section
namespace RegularJordan.ActualSlots.Accounting
open Set CurvedDudeney RegularPolygonJordan HLevel
open scoped Classical
variable {X Y : Set Plane} {D : Dissection X Y 3} {d : Dynamics.System D}
variable {p q : Pieces d}
theorem contains_congr (eq : linked p q) (x : Bool×Plane) : contains p x ↔ contains q x := by
  constructor
  · rintro ⟨a,h,ha⟩
    exact ⟨a,(linked_reverse eq).trans h,ha⟩
  · rintro ⟨a,h,ha⟩
    exact ⟨a,eq.trans h,ha⟩

theorem same_chi (h : linked p q) (s t : Bool→Finset Plane) : residualChi p s=residualChi q t := by
  have reg (b : Bool) : HLevel.level p b=HLevel.level q b := Set.ext (fun x=>contains_congr h (b,x))
  have gaps (b : Bool) : Nat.card (Cap.Gaps p b)=Nat.card (Cap.Gaps q b) := by
    apply Nat.card_congr
    apply Equiv.subtypeEquivRight
    intro g
    constructor
    · rintro ⟨x,gx,px⟩
      exact ⟨x,gx,(contains_congr h _).mp px⟩
    · rintro ⟨x,gx,qx⟩
      exact ⟨x,gx,(contains_congr h _).mpr qx⟩
  have res (b : Bool) : localRes p b=localRes q b := by
    simp only [localRes,reg]
  have a := actual_euler p s
  have c := actual_euler q t
  rw [gaps,gaps,res,res] at a
  omega

theorem at_representative (p : Pieces d) (s t : Bool→Finset Plane) :
    residualChi (component p).out s=residualChi p t :=
  same_chi (component_eq.mp (Quotient.out_eq _)) s t

theorem component_branches (d : Dynamics.System D) (extra : Bool→Finset Plane) :
    (∀ p : Pieces d,0≤residualChi p extra) ∨
      ∃ c : Component d,residualChi c.out extra<0 := by
  by_cases h : ∀ p : Pieces d,0≤residualChi p extra
  · exact Or.inl h
  · push_neg at h
    obtain ⟨p,hp⟩ := h
    exact Or.inr ⟨component p,by rwa [at_representative p extra extra]⟩

#print axioms same_chi
#print axioms component_branches
end RegularJordan.ActualSlots.Accounting
