import RegularJordan.ActualHorizontalSides
import Mathlib.Data.ZMod.Basic

/-! Flux across a real horizontal region: each interior trim occurrence
has a second copy at exactly the same physical point, while the two
outer trim points of each true cap gap contribute in pairs. Consequently
any gap-invariant weighting of real trim sites has zero total boundary. -/
set_option autoImplicit false
noncomputable section
namespace RegularJordan.ActualSlots.HLevel
open Set Function CurvedDudeney RegularPolygonJordan RegularPolygonJordan.Dynamics
open scoped Classical
variable {X Y : Set Plane} {D : Dissection X Y 3} {d : System D}
variable (p : Pieces d) (b : Bool)

def tipPoint (a : Rect.Ends p) : range (Rect.coord p b) := ⟨Rect.coord p b a,a,rfl⟩
def rimPoint (g : Cap.Gaps p b) (k : Bool) : range (Rect.coord p b) := (Cap.readGap p b (g,k)).1

private theorem zz (z : ZMod 2) : z+z=0 := by
  calc z+z=z+-z := by rw [ZMod.neg_eq_self_mod_two]
       _=0 := add_neg_cancel z

theorem boundary_is_rim (f : range (Rect.coord p b) → ZMod 2) :
    letI := Fintype.ofFinite (Rect.Selected p)
    letI := Fintype.ofFinite (Cap.Gaps p b)
    (∑ a : Rect.Ends p, f (tipPoint p b a)) =
      ∑ z : Cap.Gaps p b × Bool, f (rimPoint p b z.1 z.2) := by
  classical
  letI := Fintype.ofFinite (Rect.Selected p)
  letI : Finite (range (Rect.coord p b)) := finite_range _
  letI := Fintype.ofFinite (Rect.Interior p b)
  letI := Fintype.ofFinite (Rect.Rim p b)
  letI := Fintype.ofFinite (Cap.Gaps p b)
  obtain ⟨E,coord⟩ := Rect.component_ends p b
  let read : ((Rect.Interior p b × Bool) ⊕ Rect.Rim p b) → range (Rect.coord p b) :=
    Sum.elim (fun x=> x.1.1) (fun x=>x.1)
  have ok (a : Rect.Ends p) : read (E a)=tipPoint p b a := by
    apply Subtype.ext
    have h := coord a
    cases e : E a <;> rw [e] at h <;> exact h
  have inner : (∑ x : Rect.Interior p b × Bool, f (read (.inl x)))=0 := by
    rw [Fintype.sum_prod_type]
    simp only [read,Sum.elim_inl,Fintype.sum_bool,zz,Finset.sum_const_zero]
  calc
    (∑ a : Rect.Ends p, f (tipPoint p b a)) = ∑ w,f (read w) := by
      exact ((Finset.sum_congr rfl (fun a _ => congrArg f (ok a).symm))).trans
        (Equiv.sum_comp E (fun w=>f (read w)))
    _ = ∑ x : Rect.Rim p b, f (read (.inr x)) := by rw [Fintype.sum_sum_type,inner,zero_add]
    _ = _ := (Equiv.sum_comp (Cap.gapEnds p b).symm (fun x => f (read (.inr x)))).symm

theorem double_rim_cancels (f : range (Rect.coord p b) → ZMod 2)
    (same : ∀ g : Cap.Gaps p b,f (rimPoint p b g false)=f (rimPoint p b g true)) :
    letI := Fintype.ofFinite (Rect.Selected p)
    (∑ a : Rect.Ends p, f (tipPoint p b a))=0 := by
  classical
  letI := Fintype.ofFinite (Rect.Selected p)
  letI := Fintype.ofFinite (Cap.Gaps p b)
  rw [boundary_is_rim p b f,Fintype.sum_prod_type]
  simp only [Fintype.sum_bool,←same,zz,Finset.sum_const_zero]

/-- Any boundary colouring of global band sides which does not change
along a real cap gap yields even flux on the physical endpoint inventory. -/
theorem even_side_sum (f : Band d × Bool → ZMod 2)
    (joined : ∀ g : Cap.Gaps p b,f (innerSide p b (rimPoint p b g false))=
      f (innerSide p b (rimPoint p b g true))) :
    letI := Fintype.ofFinite (Rect.Selected p)
    (∑ a : Rect.Ends p,f (side p a))=0 := by
  let work := fun x : range (Rect.coord p b) => f (innerSide p b x)
  have h := double_rim_cancels p b work joined
  have eq (a : Rect.Ends p) : work (tipPoint p b a)=f (side p a) :=
    congrArg f (innerSide_eq p b (tipPoint p b a) a rfl)
  simpa only [eq] using h

#print axioms boundary_is_rim
#print axioms double_rim_cancels
#print axioms even_side_sum
end RegularJordan.ActualSlots.HLevel
