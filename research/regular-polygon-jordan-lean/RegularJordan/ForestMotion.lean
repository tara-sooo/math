import RegularJordan.PhysicalTrace
/-! On an actual tree there is no exceptional infinite-order case:
all graph walks between two vertices agree as transformations on every
point. No boundary word, orientation or periodicity hypothesis appears. -/
set_option autoImplicit false
noncomputable section
namespace RegularJordan.Incidence
open Set Function
variable {V E I X : Type*} [PseudoEMetricSpace X] {s t : E→V}

theorem eval_place (owner : E→I) (motion : I→X ≃ᵢ X) {a b : V}
    (w : Walk s t a b) (x : X) : w.place owner motion x = (w.eval (motion ∘ owner)) x := by
  induction w with
  | nil => rfl
  | forward e w ih => exact congrArg (motion (owner e)) ih
  | back e w ih => exact congrArg (motion (owner e)).symm ih

theorem forest_motion [Fintype E] [Fintype V]
    (r : V) (conn : ∀ v, Nonempty (Walk s t r v))
    (small : Fintype.card E<Fintype.card V) (owner : E→I) (motion : I→X ≃ᵢ X)
    (a b : V) (x : X) : (range (fun w : Walk s t a b => w.place owner motion x)).Finite := by
  classical
  let P := fun v hv => Classical.choice (exists_parent (conn v) hv)
  let f := motion ∘ owner
  have cover : treeEdges P=Finset.univ := by
    apply Finset.eq_univ_of_card
    have ht : (treeEdges P).card=Fintype.card {v : V // v≠r} := by
      unfold treeEdges
      rw [Finset.card_image_of_injective _ (parent_injective P),Finset.card_univ]
    have hv : Fintype.card {v : V // v≠r}=Fintype.card V-1 := by simp [Fintype.card_subtype_compl]
    have le := Finset.card_le_univ (treeEdges P)
    omega
  apply Set.Finite.subset (Set.finite_singleton (((frame P f b)*(frame P f a)⁻¹) x))
  rintro y ⟨w,rfl⟩
  have hg (e : E) : (frame P f (t e))⁻¹*f e*frame P f (s e)=(1:X≃ᵢX)^(0:ℤ) := by
    have h : e∈treeEdges P := cover ▸ Finset.mem_univ _
    obtain ⟨v,_,rfl⟩ := Finset.mem_image.mp h
    simpa only [zpow_zero] using parent_gauge P f v v.2
  have H := w.eval_of_gauge f (frame P f) (1:X≃ᵢX) (fun _=>0) hg
  change w.place owner motion x=_
  rw [eval_place,show motion ∘ owner=f from rfl,H,one_zpow,mul_one]

#print axioms forest_motion
end RegularJordan.Incidence
