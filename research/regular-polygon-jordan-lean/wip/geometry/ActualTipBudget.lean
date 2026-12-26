import RegularJordan.ActualCapFull
import RegularJordan.ActualClasses

/-! Real corner totals, without a choice of order on the complement.
A mark may also be a triple point. It is counted once in its physical
component, never once per incident material. -/
set_option autoImplicit false
noncomputable section
namespace RegularJordan.ActualSlots.Accounting
open Set CurvedDudeney RegularPolygonJordan RegularPolygonJordan.Dynamics
open scoped Classical
variable {X Y : Set Plane} {D : Dissection X Y 3} {d : System D}

def tipMarks {m : Bool → Finset Plane} (p : Pieces d) (b : Bool)
    (ref : ∀ x∈m b,x∈Cap.refined d b) :
    Cap.TrueTip m p b ≃ ↥((m b).filter (fun x => contains p (b,x))) where
  toFun x := ⟨x.val.val,Finset.mem_filter.mpr ⟨x.property,x.val.property.2⟩⟩
  invFun x := ⟨⟨x.val,ref x.val (Finset.mem_filter.mp x.property).1,(Finset.mem_filter.mp x.property).2⟩,
    (Finset.mem_filter.mp x.property).1⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem tip_budget {m : Bool → Finset Plane} (b : Bool) (keep : Retains d m) (side : Cap.Sides d m b)
    (rim : ∀ x∈m b,x∈Cap.rim d b) (ext : ∀ x∈m b,x∈(Dynamics.host X Y b).extremePoints ℝ) :
    ∑ c : Component d,Nat.card (Cap.TrueTip m c.out b)=(m b).card := by
  have ref : ∀ x∈m b,x∈Cap.refined d b := fun x hx =>
    (Cap.refined_iff keep side ext (rim x hx)).mpr (Or.inr (Or.inl hx))
  have count := sum_sites (m b) (fun x => (b,x)) (fun _ => (1:ℕ))
    (fun x hx => Cap.residual_realized (Cap.refined_remaining (ref x hx)))
  calc
    _ = ∑ c : Component d,((m b).filter (fun x => contains c.out (b,x))).card := by
      apply Finset.sum_congr rfl
      intro c _
      simpa only [Nat.card_eq_fintype_card,Fintype.card_coe] using Nat.card_congr (tipMarks c.out b ref)
    _ = _ := by simpa using count

theorem regular_marks_card (c u e v : ℂ) {m n : ℕ} (hu : u≠0) (hv : v≠0) (b : Bool) :
    (Cap.regularMarks c u e v m n b).card=if b then n else m := by
  cases b
  · simpa only [Cap.regularMarks,Bool.false_eq_true,if_false,
      Finset.card_image_of_injective _ (RegularJordan.vertex_injective c hu m),Finset.card_univ,Fintype.card_fin]
  · simpa only [Cap.regularMarks,if_true,
      Finset.card_image_of_injective _ (RegularJordan.vertex_injective e hv n),Finset.card_univ,Fintype.card_fin]

#print axioms tip_budget
#print axioms regular_marks_card
end RegularJordan.ActualSlots.Accounting
