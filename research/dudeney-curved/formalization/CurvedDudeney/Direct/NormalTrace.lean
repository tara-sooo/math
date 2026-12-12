import CurvedDudeney.Direct.ExceptionalPair
import CurvedDudeney.Direct.ReturnTrace
import Mathlib.Analysis.Convex.StrictConvexBetween

/-!
A unit-speed trace on the triangle is determined by its starting point
and one sample at positive distance. Thus the remaining corner argument
only has to find a local inward normal, even for the exceptional full side.
-/

set_option autoImplicit false
noncomputable section
namespace CurvedDudeney.Direct.Carrier
open Set Beta DiskCount

/-- Isometries of a real line into the Euclidean plane are affine. -/
theorem same_ray {f g : ℝ → Plane} (hf : Isometry f) (hg : Isometry g)
    {r : ℝ} (hr : 0 < r) (start : f 0 = g 0) (hit : f r = g r) : f = g := by
  have expand (a : ℝ → Plane) (h : Isometry a) (t : ℝ) :
      a t = AffineMap.lineMap (a 0) (a r) (t / r) := by
    let l := h.affineIsometryOfStrictConvexSpace.toAffineMap
    change l t = AffineMap.lineMap (l 0) (l r) (t / r)
    rw [← l.apply_lineMap, AffineMap.lineMap_apply_ring', sub_zero, div_mul_cancel₀ _ hr.ne',
      add_zero]
  funext t
  exact (expand f hf t).trans (by rw [start, hit]; exact (expand g hg t).symm)

variable {D : Three} {I : Incidence D} {F : Skeleton I}
  {J : IncidenceGeometry I} {S : SkeletonCertificate F}
  {a b : Occ F} {s : ℝ} {n : ℕ} {γ : ℝ → Plane}

/-- Check the direction using a single positive sample on the transported
interval. The full boundary inclusion follows from the return trace. -/
theorem Trace.full_normal (track : Trace J S a s n b γ)
    (long : len a.2 = equalAreaSide) (src : b.1 = false)
    {i : Fin 3} (side : Eta.heightBary (γ 0) i = 0)
    {r : ℝ} (hr : 0 < r) (hit : γ r = Eta.sideNormal i (γ 0) r) :
    FullNormal D (γ 0) := by
  have iso : Isometry (Eta.sideNormal i (γ 0)) := by
    apply Isometry.of_dist_eq
    intro t u
    rw [Real.dist_eq]
    exact (sq_eq_sq₀ dist_nonneg (abs_nonneg _)).mp
      ((Eta.sideNormal_dist_sq i (γ 0) t u).trans (sq_abs _).symm)
  have start : γ 0 = Eta.sideNormal i (γ 0) 0 := by
    apply Eta.heightBary_injective
    funext j
    rw [Eta.sideNormal_heightBary]
    split <;> simp
  have same := same_ray track.metric iso hr start hit
  refine ⟨i, owner b, side, fun t l h => ?_⟩
  have mem := track.boundary t ⟨l, long.symm ▸ h⟩
  rw [phase, src] at mem
  exact (congrFun same t) ▸ mem

namespace Assignment
variable {A : Type} [Fintype A] (L : Assignment A)
  {G : Finset (Band (Occ F))}

/-- Follow the exceptional endpoint to any intermediate step. It cannot
be at a triangle junction with an inward normal germ there. Finding one
such step in a branch-free component would eliminate this case. -/
theorem exceptional_trace (H : L.Geometry J S) (ends : L.KeepsEnds F)
    (P : (system J S).straight.Pairing G)
    (cover : Band.Cover ((system J S).straight.points (system J S).matching.regular) G)
    (counts : Counts (L.components J S H).rows P.representatives.card (J.junctions .source).card
      (J.junctions .target).card (G.filter fun g => g.label.1 = false).card
      (G.filter fun g => ¬ g.label.1 = false).card)
    (six : P.representatives.card = 6) (two : total (L.components J S H).rows sd = 2) :
    ∃ (g : ↥G) (u v : Occ F) (i j : Fin 4) (t : ℝ),
      g.val = (layout F).lines.whole u ∧ (P.mate g).val = (layout F).lines.whole v ∧
      WholeSide G i u ∧ WholeSide G j v ∧ Across i j ∧ (t = 0 ∨ t = len u.2) ∧
      ∀ k : ℕ, ∃ c f, Trace J S u t k c f ∧
        L.locate (c.1, f 0) = L.locate (siteAt u t) ∧
        (c.1, f 0) ∉ branchSites J ∧
        (c.1 = false → f 0 ∈ J.junctions .source →
          ∀ l, Eta.heightBary (f 0) l = 0 → ∀ r : ℝ, 0 < r → f r ≠ Eta.sideNormal l (f 0) r) := by
  obtain ⟨g, u, v, i, j, t, ga, gb, hu, hv, opp, ht, empty, missing⟩ :=
    L.exceptional_endpoint H ends P cover counts six two
  refine ⟨g, u, v, i, j, t, ga, gb, hu, hv, opp, ht, fun k => ?_⟩
  have leg := P.legs g
  have gap := cover.gaps _ g.property
  rw [ga] at leg gap
  obtain ⟨c, f, track, eq⟩ := L.leg_trace H ends leg gap ht k
  refine ⟨c, f, track, eq, ?_, ?_⟩
  · classical
    intro br
    have mem : (c.1, f 0) ∈ branchesIn J (L.region (L.locate (siteAt u t))) :=
      Finset.mem_filter.mpr ⟨br, eq⟩
    rw [empty] at mem
    exact Finset.notMem_empty _ mem
  · intro src site l side r hr hit
    rw [src] at eq
    exact missing ⟨_, site, eq, track.full_normal hu.length src side hr hit⟩

end Assignment
end CurvedDudeney.Direct.Carrier
