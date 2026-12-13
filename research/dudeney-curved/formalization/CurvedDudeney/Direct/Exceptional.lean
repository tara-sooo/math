import CurvedDudeney.Direct.ActualPolygons
import CurvedDudeney.Direct.WholeSides

/-!
The exceptional six-pair case. Its square has two opposite whole sides
in the return pairing. On the triangle, two distinct junctions cannot
both carry an entire inward boundary normal of square-side length.
DiskClassification uses this obstruction after transporting a square corner.
-/

set_option autoImplicit false
noncomputable section
namespace CurvedDudeney.Direct.Carrier
open Set Beta DiskCount
open scoped Classical
variable {D : Three} {I : Incidence D} {F : Skeleton I}

/-- Side 0 of the perimeter parametrization is opposite vertex 2,
side 1 opposite vertex 1, and side 2 opposite vertex 0. -/
private theorem side_index (k i : Fin 3) (t : ℝ) (ht : 0 < t) (hu : t < 1)
    (onSide : Eta.heightBary (Eta.triangleSidePoint k t) i = 0) : k.val + i.val = 2 := by
  have pos := mul_pos Eta.h_pos ht
  have lt := mul_lt_of_lt_one_right Eta.h_pos hu
  fin_cases k <;> fin_cases i <;>
    norm_num [Eta.heightBary, Eta.triangleSidePoint, Eta.h_pos.ne', ht.ne'] at onSide <;> linarith [Eta.h_pos]

/-- The lower bound of one junction per triangle side is tight. -/
theorem different_sides (J : IncidenceGeometry I) (three : (J.junctions .source).card = 3)
    {p q : Plane} (hp : p ∈ J.junctions .source) (hq : q ∈ J.junctions .source) (ne : p ≠ q)
    {i j : Fin 3} (a : Eta.heightBary p i = 0) (b : Eta.heightBary q j = 0) : i ≠ j := by
  choose t lo hi junction using Eta.triangleSide_has_junction D
  let f (k : Fin 3) := Eta.triangleSidePoint k (t k)
  have all : Finset.univ.image f = J.junctions .source := by
    apply Finset.eq_of_subset_of_card_le
    · intro z hz
      obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hz
      exact (J.junctionExact _ _).mpr (junction k)
    · have inj : Function.Injective f := by
        intro k l e
        by_contra diff
        exact Eta.triangleSide_open_disjoint diff (lo k) (hi k) (lo l) (hi l) e
      rw [Finset.card_image_of_injective _ inj, Finset.card_univ, Fintype.card_fin, three]
  rw [← all] at hp hq
  obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hp
  obtain ⟨l, _, rfl⟩ := Finset.mem_image.mp hq
  have x := side_index k i _ (lo k) (hi k) a
  have y := side_index l j _ (lo l) (hi l) b
  intro e
  exact ne (congrArg f (Fin.ext (by omega)))

def FullNormal (D : Three) (p : Plane) :=
  ∃ i owner : Fin 3, Eta.heightBary p i = 0 ∧ ∀ r : ℝ, 0 ≤ r → r ≤ equalAreaSide →
    Eta.sideNormal i p r ∈ frontier (D.pieces owner)

theorem no_two_normals (J : IncidenceGeometry I) (three : (J.junctions .source).card = 3)
    {p q : Plane} (hp : p ∈ J.junctions .source) (hq : q ∈ J.junctions .source) (ne : p ≠ q)
    (a : FullNormal D p) (b : FullNormal D q) : False := by
  obtain ⟨i, u, onP, np⟩ := a
  obtain ⟨j, v, onQ, nq⟩ := b
  exact Eta.actual_equal_normals_boundary_impossible I u v i j
    (different_sides J three hp hq ne onP onQ) p q onP onQ np nq

/-- Consequences for the very same regular cover G that gives the six pairs. -/
theorem exceptional_geometry {A : Type} [Fintype A] (J : IncidenceGeometry I)
    (S : SkeletonCertificate F) (C : Components J S A) {G : Finset (Band (Occ F))}
    (P : (system J S).straight.Pairing G)
    (cover : Band.Cover ((system J S).straight.points (system J S).matching.regular) G)
    (counts : Counts C.rows P.representatives.card (J.junctions .source).card
      (J.junctions .target).card (G.filter fun g => g.label.1 = false).card
      (G.filter fun g => ¬ g.label.1 = false).card)
    (six : P.representatives.card = 6) (two : total C.rows sd = 2) :
    G = initial F ∧ OppositeBands G ∧
      ∀ p ∈ J.junctions .source, ∀ q ∈ J.junctions .source,
        p ≠ q → FullNormal D p → FullNormal D q → False := by
  obtain ⟨zero, src, tgt⟩ : (cuts J S).card = 0 ∧ (J.junctions .source).card = 3 ∧
      (J.junctions .target).card = 2 := by
    rw [← C.sum_cuts]
    rcases (alternatives counts).2 with ordinary | seven | exceptional <;> omega
  have eq := cover_eq_initial J S cover zero
  refine ⟨eq, ?_, fun _ hp _ hq => no_two_normals J src hp hq⟩
  rw [eq]
  obtain ⟨x, y, _, sites, _, _, across⟩ := Eta.squareTwoJunctionsOpposite D I J tgt
  exact opposite_bands (exteriorFacts D) J S Eta.square_edge_frontier sites across

end CurvedDudeney.Direct.Carrier
