import CurvedDudeney.Direct.StripFamily
import CurvedDudeney.Beta.ResidualPartition

/-!
Subdivide each owner circle separately at the ends of its finitely many
strips. The remaining set is covered by finitely many connected compact
pieces. No synchronization of the two level graphs is required.
-/
set_option autoImplicit false
noncomputable section
namespace CurvedDudeney.Direct.Carrier
open Set Beta
open scoped Classical

/-- A closed connected cover, allowing singletons at subdivision sites. -/
structure Pieces (K : Set Plane) where
  sets : Finset (Set Plane)
  valid : ∀ U ∈ sets, U ⊆ K ∧ U.Nonempty ∧ IsCompact U ∧ IsPreconnected U
  covers : ∀ x ∈ K, ∃ U ∈ sets, x ∈ U

theorem residual_pieces {C : Set Plane} (circle : IsJordanCurve C)
    {B : Type} [Finite B] (cuts : B → Arc) (sub : ∀ b, (cuts b).carrier ⊆ C) :
    Nonempty (Pieces (C \ ⋃ b, arcOpen (cuts b))) := by
  obtain ⟨p, hp, q, hq, ne⟩ := (Alpha.curve_infinite circle).nontrivial
  let ends := ⋃ b, ({(cuts b).start, (cuts b).finish} : Set Plane)
  have finite : ends.Finite := Set.finite_iUnion fun b =>
    (Set.finite_singleton _).insert _
  let marks := ({p,q} : Set Plane) ∪ ends
  have fm : marks.Finite := ((Set.finite_singleton q).insert p).union finite
  obtain ⟨n, a, bound, cover, _, avoid⟩ := Delta.finite_jordan_partition circle marks fm
    p q hp hq ne (.inl (by simp)) (.inl (by simp))
  let K := C \ ⋃ b, arcOpen (cuts b)
  have whole (i : Fin n) {x : Plane} (hx : x ∈ arcOpen (a i)) (keep : x ∈ K) :
      (a i).carrier ⊆ K := by
    intro z hz
    refine ⟨bound i hz, ?_⟩
    intro hit
    obtain ⟨b, hb⟩ := mem_iUnion.mp hit
    obtain ⟨U, op, eq⟩ := arcOpen_relative_jordan circle (cuts b) (sub b)
    have off : arcOpen (a i) ⊆ Uᶜ := by
      intro y hy hyU
      have both : y ∈ arcOpen (cuts b) := eq.ge ⟨bound i hy.1, hyU⟩
      have noEnds : Disjoint (arcOpen (a i)) ({(cuts b).start, (cuts b).finish} : Set Plane) :=
        (avoid i).mono_right fun _ h => Or.inr (mem_iUnion.mpr ⟨b, h⟩)
      have all := arcOpen_subset_of_meets_without_endpoints circle (a i) (cuts b)
        (bound i) (sub b) noEnds ⟨y, hy, both⟩
      exact keep.2 (mem_iUnion.mpr ⟨b, all hx⟩)
    have cl := closure_minimal off op.isClosed_compl
    rw [closure_arcOpen] at cl
    exact cl hz (eq.le hb).2
  let candidates : Finset (Set Plane) :=
    Finset.univ.image (fun i => (a i).carrier) ∪
    (Finset.univ.image (fun i => ({(a i).start} : Set Plane)) ∪
      Finset.univ.image (fun i => ({(a i).finish} : Set Plane)))
  refine ⟨candidates.filter (· ⊆ K), ?_, ?_⟩
  · intro U hU
    obtain ⟨mem, h⟩ := Finset.mem_filter.mp hU
    refine ⟨h, ?_⟩
    simp only [candidates, Finset.mem_union, Finset.mem_image] at mem
    rcases mem with ⟨i, _, rfl⟩ | ⟨i, _, rfl⟩ | ⟨i, _, rfl⟩
    · exact ⟨range_nonempty _, isCompact_range (a i).continuous,
        isPreconnected_range (a i).continuous⟩
    · exact ⟨singleton_nonempty _, isCompact_singleton, isPreconnected_singleton⟩
    · exact ⟨singleton_nonempty _, isCompact_singleton, isPreconnected_singleton⟩
  · intro x hx
    obtain ⟨i, hi⟩ := cover x hx.1
    by_cases he : x ∈ ({(a i).start, (a i).finish} : Set Plane)
    · refine ⟨{x}, Finset.mem_filter.mpr ⟨Finset.mem_union_right _ ?_,
        singleton_subset_iff.mpr hx⟩, rfl⟩
      rw [mem_insert_iff, mem_singleton_iff] at he
      rcases he with rfl | rfl
      · exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩)
      · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩)
    · exact ⟨_, Finset.mem_filter.mpr ⟨Finset.mem_union_left _
        (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩), whole i ⟨hi, he⟩ hx⟩, hi⟩

variable {D : Three} {I : Incidence D} {F : Skeleton I}
  (J : IncidenceGeometry I) (S : SkeletonCertificate F)
  {G : Finset (Band (Occ F))} (P : (system J S).straight.Pairing G)

/-- An arc description of the already chosen strip bases. -/
structure StripArcs where
  piece : StripIndex J S P → Fin 3
  arc : StripIndex J S P → Arc
  boundary : ∀ j, (arc j).carrier ⊆ frontier (D.pieces (piece j))
  image : ∀ j, stripBase J S P j = Prod.mk (piece j) '' (arc j).carrier

theorem strip_arcs
    (cover : Band.Cover ((system J S).straight.points (system J S).matching.regular) G) :
    Nonempty (StripArcs J S P) := by
  choose i x y spec using strip_segment J S P cover
  have ne (j : StripIndex J S P) : x j ≠ y j := by
    intro eq
    have length := (spec j).1
    rw [eq, dist_self] at length
    exact (cover.gaps _ j.1.val.property).radius.ne length
  refine ⟨i, fun j => Alpha.straightSegmentArc (x j) (y j) (ne j), ?_, ?_⟩
  · intro j
    rw [Alpha.straightSegmentArc_carrier]
    exact (spec j).2.2
  · intro j
    rw [Alpha.straightSegmentArc_carrier]
    exact (spec j).2.1

namespace StripArcs
variable {J S P} (B : StripArcs J S P)

/-- The strip ends are retained when removing the relative interiors. -/
def remainder (i : Fin 3) := frontier (D.pieces i) \
  ⋃ j : {j // B.piece j = i}, arcOpen (B.arc j.val)

theorem pieces_exist (i : Fin 3) : Nonempty (Pieces (B.remainder i)) := by
  refine residual_pieces (Alpha.jordanPieceTopology _ (D.jordan i)).2.2.2.2
    (fun j : {j // B.piece j = i} => B.arc j.val) (fun j => ?_)
  have h := B.boundary j.val
  rw [j.property] at h
  exact h

def pieces (i : Fin 3) : Pieces (B.remainder i) := (B.pieces_exist i).some

theorem stays {i : Fin 3} {x : Plane} (hx : x ∈ frontier (D.pieces i))
    (off : (i, x) ∉ removed J S P) : x ∈ B.remainder i := by
  refine ⟨hx, fun hit => off ?_⟩
  obtain ⟨j, hj⟩ := mem_iUnion.mp hit
  apply mem_iUnion.mpr
  refine ⟨j.val, ?_⟩
  rw [B.image]
  exact ⟨x, hj.1, Prod.ext j.property rfl⟩

end StripArcs
end CurvedDudeney.Direct.Carrier
