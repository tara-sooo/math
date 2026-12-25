import RegularJordan.PolyCollarSides

/-!
# Choose the exterior collar test before drawing the new curve

The side of the old curve is not an input. A real exterior point in
the reserved ball is selected from the original closed set's frontier.
For *any* later regular-closed replacement with the same local line,
keeping this one point exterior forces agreement on the entire ball.
-/
noncomputable section
open Set Metric Schoenflies
namespace CurvedJ3.PolyReplace

theorem choose_unsigned_collar_guard {A : Set Plane} (hA : IsClosed A) {x : Plane}
    (hx : x∈frontier A) (hd : x∈closure (interior A)) {r : ℝ} (hr : 0<r)
    (l : Plane →ₗ[ℝ] ℝ) (hL : ∀ y∈ball x r,y∈frontier A ↔ l y=l x) :
    ∃ w∈ball x r, w∉A ∧ ∀ B : Set Plane, x∈closure (interior B) →
      (∀ y∈ball x r,y∈frontier B ↔ l y=l x) → w∉interior B →
      ∀ y∈ball x r,y∈interior A ↔ y∈interior B := by
  have hcl : x∈closure Aᶜ := by
    rw [frontier_eq_closure_inter_closure] at hx
    exact hx.2
  obtain ⟨w,hw,hwA⟩ := mem_closure_iff.mp hcl (ball x r) isOpen_ball (mem_ball_self hr)
  have hn : l w≠l x := fun he => hwA (hA.frontier_subset ((hL w hw).mpr he))
  have hwa : w∉interior A := fun h => hwA (interior_subset h)
  refine ⟨w,hw,hwA,?_⟩
  intro B hb hl hh
  rcases lt_or_gt_of_ne hn with hneg|hpos
  · exact same_side_on_retained_collar hr l hd hb hL hl hw hneg hwa hh
  · apply same_side_on_retained_collar hr (-l) hd hb
    · simpa only [LinearMap.neg_apply,neg_inj] using hL
    · simpa only [LinearMap.neg_apply,neg_inj] using hl
    · exact hw
    · exact neg_lt_neg hpos
    · exact hwa
    · exact hh

end CurvedJ3.PolyReplace
#print axioms CurvedJ3.PolyReplace.choose_unsigned_collar_guard
