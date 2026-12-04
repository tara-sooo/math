import CurvedDudeney.Finite

set_option autoImplicit false
noncomputable section
namespace CurvedDudeney.Delta

/-- Same direction condition as the fixed-base Zeta.DirectionControl, stated
here to avoid importing Zeta (which imports Delta). In integration the shared
definition should precede both modules. No direction event is a premise. -/
def ProjectionDirections (K : Subfield ℝ) {D : Three} (G : RetainedDiagram D) : Prop :=
  (∀ (i : Fin 3) (v : Plane), (∀ j : Fin 2, v j ∈ K) →
    ∀ j : Fin 2, (D.motion i v - D.motion i 0) j ∈ K) ∧
  ∀ c p, p ∈ G.passCarrier c →
    ∃ (t : ℝ) (w : Plane), p.2 - p.1 = t • w ∧ w ≠ 0 ∧ ∀ i : Fin 2, w i ∈ K

/-- The propagation part of R3 §4.2. Ranks are those of the vertex graph
components, supplied with their proved zero-rank equivalences. An actual
triangle leaf reaches every corner of its own boundary cycle. If every
leaf slot has rank zero, both slots of every retained edge have rank zero.

The remaining Delta geometry/graph lemma is allTreeDirections (integer
angles and rational rays from tree components). The separate Zeta
projection obstruction is the explicit final argument, not Events. -/
theorem rank_visible_of_projection {D : Three} (G : RetainedDiagram D)
    (O : Overlap G) (K : Subfield ℝ)
    (rank : (c : Placement) → Fin (G.siteCount c) → ℕ)
    (sameCorner : ∀ c i, G.site c i true = G.site c (G.next i) false)
    (zeroAlongEdge : ∀ c i,
      rank c (G.site c i false) = 0 ↔ rank c (G.site c i true) = 0)
    (zeroAcross : ∀ i b,
      rank .source (G.site .source i b) = 0 ↔ rank .target (G.site .target i b) = 0)
    (sourceReach : ∀ i, ∃ j,
      O.twin (.source, j) = (.source, j) ∧
      Relation.ReflTransGen (fun a b : Fin G.edgeCount => G.next a = b) j i)
    (allTreeDirections : (∀ c i b, rank c (G.site c i b) = 0) →
      ProjectionDirections K G)
    (projection : ProjectionDirections K G → False) :
    ∃ (e : Occurrence G) (b : Bool), O.twin e = e ∧
      0 < rank e.1 (G.site e.1 e.2 b) := by
  classical
  by_contra h
  have hleaf : ∀ (e : Occurrence G), O.twin e = e → ∀ b,
      rank e.1 (G.site e.1 e.2 b) = 0 := by
    intro e he b
    by_contra hn
    exact h ⟨e, b, he, by omega⟩
  have hstep : ∀ i j, G.next i = j →
      rank .source (G.site .source i false) = 0 →
      rank .source (G.site .source j false) = 0 := by
    intro i j hij hi
    subst j
    rw [← sameCorner .source i]
    exact (zeroAlongEdge .source i).mp hi
  have hs : ∀ i, rank .source (G.site .source i false) = 0 := by
    intro i
    obtain ⟨j, hj, hji⟩ := sourceReach i
    have hj' := hleaf (.source, j) hj false
    induction hji with
    | refl => exact hj'
    | tail _ hbc ih => exact hstep _ _ hbc ih
  have hsource : ∀ i b, rank .source (G.site .source i b) = 0 := by
    intro i b
    cases b with
    | false => exact hs i
    | true => exact (zeroAlongEdge .source i).mp (hs i)
  apply projection
  apply allTreeDirections
  intro c i b
  cases c with
  | source => exact hsource i b
  | target => exact (zeroAcross i b).mp (hsource i b)

end CurvedDudeney.Delta
