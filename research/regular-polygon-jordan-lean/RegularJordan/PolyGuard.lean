import RegularJordan.PolyCoverage
import CurvedDudeney.Alpha.Topology
import Mathlib.Analysis.Convex.GaugeRescale
import Mathlib.Analysis.Normed.Module.Ball.Homeomorph
import Mathlib.Analysis.Normed.Module.Connected

/-!
# Exterior escape paths, actual two banks, and the punctured host

The auxiliary geometric supplies needed by the undirected coverage
argument. The original source of a guard is an arbitrary actual
Jordan disk, not a polygon or a parametrized tame boundary. The finite
punctures may be anywhere. Every compact convex host with nonempty
interior, in particular a regular polygon, satisfies the connected-
punctured-host test. No integer winding or face count is required.
-/
noncomputable section
open Set Metric CurvedDudeney CurvedDudeney.Alpha
namespace CurvedJ3.PolyReplace

/-- The complement of the actual closed Jordan piece is exactly the
connected, unbounded exterior, including for Jordan curves of positive area. -/
theorem jordan_exterior {A : Set Plane} (h : IsJordanPiece A) :
    IsOpen Aᶜ ∧ IsConnected Aᶜ ∧ ¬ Bornology.IsBounded Aᶜ := by
  obtain ⟨C,hC,rfl⟩ := h
  rw [jordanInside_eq_upstream]
  have hsep := jordan_separates hC
  have he : (C ∪ Schoenflies.inside C)ᶜ = Schoenflies.outside C := by
    ext x
    constructor
    · intro hx
      have h0 : x ∉ C := fun hc => hx (Or.inl hc)
      exact ⟨h0,fun hb => hx (Or.inr ⟨h0,hb⟩)⟩
    · rintro ⟨h0,h1⟩ (hx|hi)
      · exact h0 hx
      · exact h1 hi.2
  exact ⟨(Schoenflies.isClosed_union_inside hsep).isOpen_compl,he ▸ hsep.isConnected_outside,
    he ▸ hsep.not_isBounded_outside⟩

/-- A compact connected guard joining any given exterior marker to a
common far witness without touching any point of the old piece. No
small tubular distance has to be estimated. -/
theorem compact_exterior_guard {A : Set Plane} (h : IsJordanPiece A)
    {w z : Plane} (hw : w ∉ A) (hz : z ∉ A) :
    ∃ K : Set Plane, IsCompact K ∧ IsPreconnected K ∧ w∈K ∧ z∈K ∧ Disjoint K A := by
  obtain ⟨ho,hc,_⟩ := jordan_exterior h
  obtain ⟨p,hp⟩ := (ho.isConnected_iff_isPathConnected.mp hc).joinedIn w hw z hz
  refine ⟨range p,(isCompact_range p.continuous),isPreconnected_range p.continuous,
    ⟨0,p.source⟩,⟨1,p.target⟩,?_⟩
  exact Set.disjoint_left.mpr fun _ ⟨t,ht⟩ ha => hp t (ht ▸ ha)

/-- Avoiding the retained compact guard in every tube of the new
boundary certifies the marker remains outside the new disk. -/
theorem escaped_marker {A K : Set Plane} {w z : Plane}
    (hdis : Disjoint K (frontier A)) (hconn : IsPreconnected K)
    (hw : w∈K) (hz : z∈K) (hfar : z∉A) : w ∉ interior A := by
  rcases interior_all_or_none hconn hdis with hi | ho
  · exact (hfar (interior_subset (hi hz))).elim
  · exact fun h => ho hw (subset_closure (interior_subset h))

/-- If the whole new graph is contained in the original host, any
bounded Jordan disk with boundary on it is contained in the host too.
This works with any Jordan host, not merely a convex host. -/
theorem disk_stays_in_jordan_host {H A : Set Plane} (hH : IsJordanPiece H)
    (hA : IsJordanPiece A) (hfr : frontier A ⊆ H) : A ⊆ H := by
  obtain ⟨_,hex,hu⟩ := jordan_exterior hH
  have htop := jordanPieceTopology A hA
  have hd : Disjoint Hᶜ (frontier A) := Set.disjoint_left.mpr fun _ hx hf => hx (hfr hf)
  rcases interior_all_or_none hex.isPreconnected hd with hi | ho
  · exact (hu (htop.1.isBounded.subset (hi.trans interior_subset))).elim
  · intro x hx
    by_contra hh
    exact ho hh (subset_closure hx)

/-- Noncoincidence of the new frontiers is enough to distinguish
complementary components; the old interior face witnesses are not needed. -/
theorem disjoint_of_distinct_boundaries {I : Type*} (G : Set Plane)
    (A : I → Set Plane) (hA : ∀ i, IsJordanPiece (A i)) (hF : ∀ i, frontier (A i) ⊆ G)
    (ha : ∀ i, Disjoint G (interior (A i))) (hneq : Pairwise fun i j => frontier (A i) ≠ frontier (A j)) :
    Pairwise fun i j => Disjoint (interior (A i)) (interior (A j)) := by
  intro i j hij
  apply Set.disjoint_left.mpr
  intro x hxi hxj
  have hi := jordanPieceTopology _ (hA i)
  have hj := jordanPieceTopology _ (hA j)
  have he := (interior_is_graph_component (hF i) (ha i) hi.2.2.1.isPreconnected hxi).symm.trans
    (interior_is_graph_component (hF j) (ha j) hj.2.2.1.isPreconnected hxj)
  exact hneq hij (congrArg frontier (hi.2.2.2.1.symm.trans ((congrArg closure he).trans hj.2.2.2.1)))

/-- The actual two half-balls at a nonvertex of a straight physical
edge satisfy the two-bank lemma, in either placement and orientation. -/
theorem cover_at_linear_edge {I : Type*} [Finite I] (G : Set Plane) (P : I → Set Plane)
    (hP : ∀ i, closure (interior (P i)) = P i) (hF : ∀ i, frontier (P i) ⊆ G)
    (ha : ∀ i, Disjoint G (interior (P i)))
    (hd : Pairwise fun i j => Disjoint (interior (P i)) (interior (P j)))
    (hD : Dense Gᶜ) {i j : I} (hij : i≠j) {x : Plane} (hx : x∈P i) (hy : x∈P j)
    {r : ℝ} (hr : 0 < r) (l : Plane →ₗ[ℝ] ℝ)
    (hline : ∀ y ∈ ball x r, y∈G ↔ l y=l x) : x ∈ interior (⋃ k, P k) := by
  let L := ball x r ∩ {y | l y < l x}
  let R := ball x r ∩ {y | l x < l y}
  have hL : Convex ℝ L := (convex_ball x r).inter (convex_halfSpace_lt l.isLinear (l x))
  have hR : Convex ℝ R := (convex_ball x r).inter (convex_halfSpace_gt l.isLinear (l x))
  have hn : ball x r ⊆ ⋃ k, P k := by
    apply cover_near_two_sided_edge G P hP hF ha hd hD hij hx hy isOpen_ball (mem_ball_self hr)
      hL.isPreconnected hR.isPreconnected
    · exact fun y hy hg => hy.2.ne ((hline y hy.1).mp hg)
    · exact fun y hy hg => hy.2.ne' ((hline y hy.1).mp hg)
    · intro y hy
      rcases lt_trichotomy (l y) (l x) with h|h|h
      · exact Or.inl ⟨hy.1,h⟩
      · exact (hy.2 ((hline y hy.1).mpr h)).elim
      · exact Or.inr ⟨hy.1,h⟩
  exact mem_interior_iff_mem_nhds.mpr (Filter.mem_of_superset (ball_mem_nhds _ hr) hn)

/-- The punctured interior of any nondegenerate bounded convex plane
host is preconnected and dense in that host, even with arbitrary finite
marked vertices removed. -/
theorem punctured_convex_host {H V : Set Plane} (hH : Convex ℝ H) (hcomp : IsCompact H)
    (hne : (interior H).Nonempty) (hv : V.Finite) :
    IsPreconnected (interior H \ V) ∧ H ⊆ closure (interior H \ V) := by
  obtain ⟨F,hint,_,_⟩ := exists_homeomorph_image_interior_closure_frontier_eq_unitBall
    hH hne hcomp.isBounded
  let h : ↥(interior H) ≃ₜ Plane :=
    ((F.image (interior H)).trans (Homeomorph.setCongr hint)).trans Homeomorph.unitBall.symm
  let f : Plane → Plane := fun z => (h.symm z : Plane)
  have hf : Continuous f := continuous_subtype_val.comp h.symm.continuous
  have hinj : Function.Injective f := Subtype.val_injective.comp h.symm.injective
  have hv' : (f ⁻¹' V).Finite := hv.preimage hinj.injOn
  have hrank : 1 < Module.rank ℝ Plane := Module.one_lt_rank_of_one_lt_finrank
    (by rw [finrank_euclideanSpace_fin]; decide)
  have hconn := (hv'.countable.isPathConnected_compl_of_one_lt_rank hrank).isConnected.isPreconnected
  have heq : f '' (f ⁻¹' V)ᶜ = interior H \ V := by
    ext x
    constructor
    · rintro ⟨z,hz,rfl⟩; exact ⟨(h.symm z).property,hz⟩
    · rintro ⟨hx,hv0⟩
      refine ⟨h ⟨x,hx⟩,?_,?_⟩
      · change f (h ⟨x,hx⟩) ∉ V; simpa [f] using hv0
      · simp [f]
  refine ⟨heq ▸ hconn.image f hf.continuousOn,?_⟩
  have hvD : Dense Vᶜ := hv.countable.dense_compl ℝ
  have hsub : interior H ⊆ closure (interior H \ V) := hvD.open_subset_closure_inter isOpen_interior
  have hh : closure (interior H) = H := (hH.closure_interior_eq_closure_of_nonempty_interior hne).trans hcomp.isClosed.closure_eq
  calc H = closure (interior H) := hh.symm
       _ ⊆ closure (interior H \ V) := closure_minimal hsub isClosed_closure

end CurvedJ3.PolyReplace

#print axioms CurvedJ3.PolyReplace.compact_exterior_guard
#print axioms CurvedJ3.PolyReplace.cover_at_linear_edge
#print axioms CurvedJ3.PolyReplace.punctured_convex_host
