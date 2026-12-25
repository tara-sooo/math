import RegularJordan.PolyCoverage
import RegularJordan.PolyLinear

/-!
# Recover the occupied side of every preserved straight collar

One verified exterior point in a retained collar ball determines both
sides of the actual closed disk. No winding numbers, corner angles or
local rotation systems are inputs. This also works for a positive-area
old Jordan boundary. Use simultaneously for every old and new collar in
one owner's cycle, with the same guarded exterior test point.
-/
noncomputable section
open Set Metric Schoenflies
namespace CurvedJ3.PolyReplace

theorem opposite_banks_of_exterior_marker {X : Type*} [TopologicalSpace X] {A U L R : Set X}
    {x w : X} (hx : x∈closure (interior A)) (hU : IsOpen U) (hxU : x∈U)
    (hl : IsPreconnected L) (hr : IsPreconnected R) (hL : Disjoint L (frontier A))
    (hR : Disjoint R (frontier A)) (hside : ∀ y∈U,y∉frontier A → y∈L ∨ y∈R)
    (hw : w∈L) (he : w∉interior A) : L ⊆ (closure A)ᶜ ∧ R ⊆ interior A := by
  have hleft : L⊆(closure A)ᶜ := (interior_all_or_none hl hL).resolve_left (fun hi => he (hi hw))
  obtain ⟨y,hyU,hy⟩ := mem_closure_iff.mp hx U hU hxU
  have hright : y∈R := (hside y hyU (fun h => h.2 hy)).resolve_left
    (fun h => hleft h (subset_closure (interior_subset hy)))
  exact ⟨hleft,(interior_all_or_none hr hR).resolve_right
    (fun ho => ho hright (subset_closure (interior_subset hy)))⟩

/-- Sign-normalization: the guarded exterior witness is on the negative
side of the linear functional. Negate the functional for a reversed
collar. Then on the entire ball positive sign is *equivalent* to actual
interior membership. -/
theorem linear_collar_interior {A : Set Plane} {x w : Plane} {r : ℝ} (hr : 0<r)
    (l : Plane →ₗ[ℝ] ℝ) (hx : x∈closure (interior A))
    (hline : ∀ y∈ball x r, y∈frontier A ↔ l y=l x)
    (hw : w∈ball x r) (hneg : l w<l x) (hout : w∉interior A) :
    ∀ y∈ball x r,y∈interior A ↔ l x<l y := by
  let L := ball x r ∩ {y | l y<l x}
  let R := ball x r ∩ {y | l x<l y}
  have hL : Convex ℝ L := (convex_ball x r).inter (convex_halfSpace_lt l.isLinear (l x))
  have hR : Convex ℝ R := (convex_ball x r).inter (convex_halfSpace_gt l.isLinear (l x))
  obtain ⟨hleft,hright⟩ := opposite_banks_of_exterior_marker hx isOpen_ball (mem_ball_self hr)
    hL.isPreconnected hR.isPreconnected
    (Set.disjoint_left.mpr (fun y hy h => hy.2.ne ((hline y hy.1).mp h)))
    (Set.disjoint_left.mpr (fun y hy h => hy.2.ne' ((hline y hy.1).mp h)))
    (fun y hy h => by
      rcases lt_or_gt_of_ne (fun he => h ((hline y hy).mpr he)) with hn|hp
      · exact Or.inl ⟨hy,hn⟩
      · exact Or.inr ⟨hy,hp⟩) ⟨hw,hneg⟩ hout
  intro y hy
  constructor
  · intro hi
    by_contra! hlo
    rcases hlo.lt_or_eq with hh|he
    · exact hleft ⟨hy,hh⟩ (subset_closure (interior_subset hi))
    · exact ((hline y hy).mpr he).2 hi
  · exact fun h => hright ⟨hy,h⟩

theorem same_side_on_retained_collar {A B : Set Plane} {x w : Plane} {r : ℝ} (hr : 0<r)
    (l : Plane →ₗ[ℝ] ℝ) (hA : x∈closure (interior A)) (hB : x∈closure (interior B))
    (a : ∀ y∈ball x r, y∈frontier A ↔ l y=l x)
    (b : ∀ y∈ball x r, y∈frontier B ↔ l y=l x)
    (hw : w∈ball x r) (hn : l w<l x) (ha : w∉interior A) (hb : w∉interior B) :
    ∀ y∈ball x r,y∈interior A ↔ y∈interior B := fun y hy =>
  (linear_collar_interior hr l hA a hw hn ha y hy).trans
    (linear_collar_interior hr l hB b hw hn hb y hy).symm

end CurvedJ3.PolyReplace
#print axioms CurvedJ3.PolyReplace.same_side_on_retained_collar
