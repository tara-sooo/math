import H1Bridge
import PolygonDissection.ProblemStatement

/-! Transport of the exact LtS model to the external product-plane model.
External definitions: kanicoro0/triangle-square-dissection, v1.0.0,
commit 32094203b7074c781eac1f485156bd4259f18b98 (Apache-2.0).
The external lower-bound theorem is not assumed as an axiom. The frontier
bridge is stated explicitly as a premise until it is proved. -/

namespace A110312Transport
open Set MeasureTheory OMA.S_oeis_a110312
open PolygonDissection.ProblemStatement
noncomputable section

def coord : P ≃L[ℝ] Plane :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 => ℝ)).trans
    (ContinuousLinearEquiv.finTwoArrow ℝ ℝ)

theorem coord_apply (x : P) : coord x = (x 0, x 1) := rfl

theorem coord_dist (x y : P) : sqDist (coord x) (coord y) = dist x y ^ 2 := by
  rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two]
  simp [coord_apply,sqDist,Real.dist_eq,sq_abs]

def move (g : P ≃ᵢ P) : RigidMotion where
  toEquiv := coord.toEquiv.symm.trans (g.toEquiv.trans coord.toEquiv)
  preserves := by
    intro x y
    change sqDist (coord (g (coord.symm x))) (coord (g (coord.symm y))) =
      sqDist x y
    rw [coord_dist, g.dist_eq]
    have he := coord_dist (coord.symm x) (coord.symm y)
    simpa only [coord.apply_symm_apply] using he.symm

theorem move_image (g : P ≃ᵢ P) (S : Set P) :
    (move g).toEquiv '' (coord '' S) = coord '' (g '' S) := by
  rw [image_image,image_image]
  congr 1
  funext x
  change coord (g (coord.symm (coord x))) = coord (g x)
  rw [coord.symm_apply_apply]

theorem transport_interior (S : Set P) :
    interior (coord '' S) = coord '' interior S :=
  (coord.toHomeomorph.image_interior S).symm

theorem transport_square (s : ℝ) :
    coord '' OMA.S_oeis_a110312.square s =
      PolygonDissection.ProblemStatement.square s := by
  ext x
  constructor
  · rintro ⟨y,hy,rfl⟩
    simpa only [coord_apply] using hy
  · intro hx
    refine ⟨coord.symm x, ?_, coord.apply_symm_apply x⟩
    have he : coord (coord.symm x) ∈ PolygonDissection.ProblemStatement.square s := by
      rwa [coord.apply_symm_apply]
    simpa only [coord_apply] using he

theorem transport_piece {S : Set P} (h : IsPolygonalPiece S)
    (front : PolygonalBoundary (coord '' S)) :
    InteriorConnectedPolygon (coord '' S) := by
  obtain ⟨hc,hconn,hne,hi⟩ := A110312Triangle.piece_basic h
  refine ⟨⟨hc.image coord.continuous,hconn.image coord.continuous.continuousOn,?_,front⟩,?_⟩
  · rw [transport_interior]
    exact hne.image _
  · rw [transport_interior]
    exact hi.image coord.continuous.continuousOn

/-- Both interior-disjoint covers and the independent Euclidean motions
are transported, including orientation reversal. -/
theorem transport_dissection {A B : Set P} {k : ℕ}
    (h : DissectsInto A B k)
    (front : ∀ S : Set P, IsPolygonalPiece S → PolygonalBoundary (coord '' S)) :
    CommonDissection InteriorConnectedPolygon (coord '' A) (coord '' B) k := by
  obtain ⟨p,g,hp,hA,hdA,hB,hdB⟩ := h
  refine ⟨fun i => coord '' p i, fun i => move (g i), fun i => transport_piece (hp i) (front _ (hp i)),
    ?_,?_,?_,?_⟩
  · rw [← image_iUnion,hA]
  · simp_rw [move_image,← image_iUnion,hB]
  · intro i j hij
    rw [transport_interior,transport_interior]
    exact Set.disjoint_image_of_injective coord.injective (hdA hij)
  · intro i j hij
    rw [move_image,move_image,transport_interior,transport_interior]
    exact Set.disjoint_image_of_injective coord.injective (hdB hij)

/-- The product-coordinate map preserves actual Lebesgue measure, not only
a separately normalized scalar area. -/
theorem coord_measure : MeasurePreserving coord volume volume := by
  have h := (volume_preserving_finTwoArrow ℝ).comp
    (PiLp.volume_preserving_ofLp (Fin 2))
  exact h

theorem volume_image (S : Set P) :
    volume (coord '' S) = volume S := by
  have h := coord_measure.measure_preimage_emb coord.toHomeomorph.measurableEmbedding
    (coord '' S)
  rw [preimage_image_eq _ coord.injective] at h
  exact h.symm

theorem transport_area {A B : Set P} {k : ℕ} (h : DissectsInto A B k) :
    volume (coord '' A) = volume (coord '' B) := by
  rw [volume_image,volume_image]
  exact A110312Triangle.dissects_volume h

/-- Transfer a measured lower bound with the exact external dissection
predicate. The remaining inputs are the finite-segment frontier lemma,
canonical placement, and the actual external theorem. -/
theorem exclude_small
    (front : ∀ S : Set P, IsPolygonalPiece S → PolygonalBoundary (coord '' S))
    (lower : ∀ a s : ℝ, 0 < a → 0 < s →
      ∀ T U : Set Plane, RigidImage (triangle a) T →
        RigidImage (PolygonDissection.ProblemStatement.square s) U →
        volume T = volume U → ¬ AtMostThree InteriorConnectedPolygon T U)
    (placement : RigidImage (triangle (Real.sqrt 3)) (coord '' regularPolygon 3))
    {k : ℕ} (hk : k ≤ 3) {s : ℝ} (hs : 0 < s)
    (hd : DissectsInto (regularPolygon 3) (OMA.S_oeis_a110312.square s) k) : False := by
  have hsq : RigidImage (PolygonDissection.ProblemStatement.square s)
      (coord '' OMA.S_oeis_a110312.square s) := by
    rw [transport_square]
    exact ⟨⟨Equiv.refl _,fun _ _ => rfl⟩,by simp⟩
  exact lower (Real.sqrt 3) s (Real.sqrt_pos.2 (by norm_num)) hs _ _
    placement hsq (transport_area hd) ⟨k,hk,transport_dissection hd front⟩

end
end A110312Transport
