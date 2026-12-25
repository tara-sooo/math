import PolygonDissection.ProblemStatement
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Analysis.Convex.Hull

/-! Exact change of model between the Euclidean plane used for the curved proof
and the real product plane with explicitly squared Euclidean distances used in
Ariga's polygonal theorem. The product metric itself is not Euclidean. -/
namespace JordanDissection.PolygonalCoordinates
open Set PolygonDissection.ProblemStatement
noncomputable section

abbrev EPlane := EuclideanSpace ℝ (Fin 2)

/-- Underlying coordinate homeomorphism; it is not claimed to preserve the default product metric. -/
def coords : EPlane ≃ₜ Plane :=
  (EuclideanSpace.equiv (Fin 2) ℝ).toHomeomorph.trans (Homeomorph.finTwoArrow (X := ℝ))

@[simp] theorem coords_apply (x : EPlane) : coords x = (x 0, x 1) := rfl

/-- Linear transport sends any convex hull to its coordinate hull, including regular hosts. -/
theorem coords_convexHull (P : Set EPlane) :
    coords '' convexHull ℝ P = convexHull ℝ (coords '' P) := by
  let e := (EuclideanSpace.equiv (Fin 2) ℝ).toLinearEquiv.trans (LinearEquiv.finTwoArrow ℝ ℝ)
  exact e.toLinearMap.image_convexHull P

theorem sqDist_coords (x y : EPlane) : sqDist (coords x) (coords y) = dist x y ^ 2 := by
  simp [sqDist, EuclideanSpace.dist_sq_eq, Fin.sum_univ_two, Real.dist_eq]

/-- Conjugating an arbitrary plane isometry gives exactly the motion accepted by PD,
including orientation reversing isometries. -/
def rigid (f : EPlane ≃ᵢ EPlane) : RigidMotion where
  toEquiv := (coords.toEquiv.symm.trans f.toEquiv).trans coords.toEquiv
  preserves x y := by
    obtain ⟨x,rfl⟩ := coords.surjective x
    obtain ⟨y,rfl⟩ := coords.surjective y
    change sqDist (coords (f (coords.symm (coords x)))) (coords (f (coords.symm (coords y)))) = _
    rw [coords.symm_apply_apply, coords.symm_apply_apply, sqDist_coords, f.dist_eq, sqDist_coords]

@[simp] theorem rigid_coords (f : EPlane ≃ᵢ EPlane) (x : EPlane) :
    (rigid f).toEquiv (coords x) = coords (f x) := by
  change coords (f (coords.symm (coords x))) = _
  rw [coords.symm_apply_apply]

theorem rigid_image (f : EPlane ≃ᵢ EPlane) (P : Set EPlane) :
    (rigid f).toEquiv '' (coords '' P) = coords '' (f '' P) := by
  ext y
  constructor
  · rintro ⟨_,⟨x,hx,rfl⟩,rfl⟩
    exact ⟨_,⟨x,hx,rfl⟩,(rigid_coords f x).symm⟩
  · rintro ⟨_,⟨x,hx,rfl⟩,rfl⟩
    exact ⟨_,⟨x,hx,rfl⟩,rigid_coords f x⟩

private theorem pairwise_interior_image {k : ℕ} {P : Fin k → Set EPlane}
    (hd : Pairwise (fun i j => Disjoint (interior (P i)) (interior (P j)))) :
    Pairwise (fun i j => Disjoint (interior (coords '' P i)) (interior (coords '' P j))) := by
  intro i j hij
  rw [← coords.image_interior, ← coords.image_interior]
  apply Set.disjoint_left.mpr
  rintro _ ⟨x,hx,rfl⟩ ⟨y,hy,ey⟩
  exact (Set.disjoint_left.mp (hd hij)) hx ((coords.injective ey) ▸ hy)

/-- Transfers both closed covers, individual motions and disjoint ambient interiors. The
geometry to be supplied by the approximation proof is only membership in `kind`. -/
theorem commonDissection {H G : Set EPlane} {k : ℕ} (kind : Set Plane → Prop)
    (P : Fin k → Set EPlane) (f : Fin k → EPlane ≃ᵢ EPlane)
    (pieces : ∀ i, kind (coords '' P i))
    (src : (⋃ i, P i) = H) (dst : (⋃ i, f i '' P i) = G)
    (ds : Pairwise (fun i j => Disjoint (interior (P i)) (interior (P j))))
    (dt : Pairwise (fun i j => Disjoint (interior (f i '' P i)) (interior (f j '' P j)))) :
    CommonDissection kind (coords '' H) (coords '' G) k := by
  refine ⟨fun i => coords '' P i, fun i => rigid (f i), pieces, ?_, ?_, pairwise_interior_image ds, ?_⟩
  · rw [← Set.image_iUnion, src]
  · simp only [rigid_image, ← Set.image_iUnion, dst]
  · simpa only [rigid_image] using (pairwise_interior_image dt)

#print axioms commonDissection
end
end JordanDissection.PolygonalCoordinates
