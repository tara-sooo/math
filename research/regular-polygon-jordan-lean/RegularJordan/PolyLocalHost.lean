import RegularJordan.PolySoup
import RegularJordan.PolyWeakOutput

/-!
# Exact host certification without subdividing or ordering the replacement segments

The linear exceptional set is computed directly from arbitrary polylines.
At its other points two-owner incidence is checked on the *old physical-edge
indexing*, not on every new primitive segment. Thus the redrawing need
not produce any new rotation system, subdivision or face enumeration.
-/
noncomputable section
open Set Metric CurvedDudeney CurvedDudeney.Alpha
namespace CurvedJ3.PolyReplace

theorem polyPairs_sound : ∀ l : List Plane, ∀ p ∈ polyPairs l,
    segment ℝ p.1 p.2 ⊆ Schoenflies.poly l
  | [],_,h => by simp [polyPairs] at h
  | [a],p,h => by
    have he : p=(a,a) := by simpa only [polyPairs,List.mem_singleton] using h
    subst p
    simp
  | a::b::l,p,h => by
    rw [Schoenflies.poly_cons_cons]
    rcases List.mem_cons.mp h with hp|hp
    · subst p; exact subset_union_left
    · exact (polyPairs_sound (b::l) p hp).trans subset_union_right

theorem finite_polyline_regular {T : Type*} [Finite T] (l : T→List Plane) :
    ∃ V : Set Plane, V.Finite ∧ ∀ x∈(⋃ t, Schoenflies.poly (l t)) \ V,
      ∃ r > 0, ∃ a : Plane →ₗ[ℝ] ℝ, ∀ y ∈ ball x r,
        y∈(⋃ t, Schoenflies.poly (l t)) ↔ a y=a x := by
  let Q := ⋃ t, {p : Plane×Plane | p∈polyPairs (l t)}
  have hQ : Q.Finite := finite_iUnion fun e => (polyPairs (l e)).finite_toSet
  letI : Finite Q := hQ
  have hset : (⋃ t, Schoenflies.poly (l t))=⋃ p : Q, segment ℝ p.val.1 p.val.2 := by
    ext x
    simp only [mem_iUnion]
    constructor
    · rintro ⟨e,he⟩
      obtain ⟨p,hp,hm⟩ := polyPairs_cover (l e) x he
      exact ⟨⟨p,mem_iUnion.mpr ⟨e,hp⟩⟩,hm⟩
    · rintro ⟨p,h⟩
      obtain ⟨e,he⟩ := mem_iUnion.mp p.property
      exact ⟨e,polyPairs_sound (l e) p.val he h⟩
  rw [hset]
  exact finite_soup_regular (fun p : Q => p.val.1) (fun p : Q => p.val.2)

/-- Global output from actual new physical-edge data. Unlike
`exact_one_host_of_undirected_drawing`, segment overlaps across the
vertex lists do not have to be classified separately. `V₀` can just be
the old physical endpoints. -/
theorem exact_host_of_physical_edges {I T F : Type*} [Finite I] [Nonempty I] [Finite T]
    (H : Set Plane) (hcov : Convex ℝ H) (hcomp : IsCompact H) (hinter : (interior H).Nonempty)
    (hhost : IsJordanPiece H) (C : I→Set Plane) (hC : ∀ i, IsJordanCurve (C i))
    (hneq : Pairwise fun i j => C i≠C j)
    (l : T→List Plane) (G : Set Plane) (hpoly : G=⋃ t, Schoenflies.poly (l t))
    (hcycles : G=⋃ i, C i) (hG : G⊆H) (V₀ : Set Plane) (hV₀ : V₀.Finite)
    (hpairs : ∀ x∈G, x∈interior H → x∉V₀ → ∃ i j, i≠j ∧ x∈C i ∧ x∈C j)
    (O : F → Set Plane) (hO : G=⋃ f, closure (O f)) (hconn : ∀ f, IsPreconnected (O f))
    (hguard : ∀ i f, O f ⊆ C i ∨ (Disjoint (O f) (C i) ∧
      ∃ w ∈ O f, ∃ K : Set Plane, IsPreconnected K ∧ w∈K ∧
        (∃ z∈K, z∉H) ∧ Disjoint K (C i))) :
    (⋃ i, filled (C i)) = H ∧
      Pairwise (fun i j => Disjoint (interior (filled (C i))) (interior (filled (C j)))) := by
  let P := fun i => filled (C i)
  have hp (i : I) : IsJordanPiece (P i) := filled_jordan (hC i)
  have hF (i : I) : frontier (P i)=C i := filled_frontier (hC i)
  have hsub (i : I) : frontier (P i) ⊆ G := by rw [hF,hcycles]; exact subset_iUnion _ _
  have hh (i : I) : P i ⊆ H := disk_stays_in_jordan_host hhost (hp i) ((hsub i).trans hG)
  have ha (i : I) : Disjoint G (interior (P i)) := by
    rw [hO]
    apply marked_graph_avoids_interior O (P i) hconn
    intro f
    rcases hguard i f with h | ⟨hd,w,hw,K,hk,hwk,⟨z,hz,hzH⟩,hK⟩
    · exact Or.inl ((hF i).symm ▸ h)
    · refine Or.inr ⟨(hF i).symm ▸ hd,w,hw,?_⟩
      exact escaped_marker ((hF i).symm ▸ hK) hk hwk hz (fun h => hzH (hh i h))
  have hdis := disjoint_of_distinct_boundaries G P hp hsub ha (fun i j hij => by
    change frontier (P i) ≠ frontier (P j)
    rw [hF i,hF j]; exact hneq hij)
  have hG' : G = ⋃ i, frontier (P i) := by simpa only [hF] using hcycles
  have hclosed (i : I) : IsClosed (P i) := (jordanPieceTopology _ (hp i)).1.isClosed
  have hD : Dense Gᶜ := hG' ▸ dense_off_closed_frontiers P hclosed
  obtain ⟨B,hB,hregular⟩ := finite_polyline_regular l
  let V := V₀ ∪ B
  have hV : V.Finite := hV₀.union hB
  obtain ⟨hcon,hdense⟩ := punctured_convex_host hcov hcomp hinter hV
  refine ⟨exact_cover_from_nonvertex_neighborhoods H G V P hclosed hh hsub hdense hcon ?_ ?_,hdis⟩
  · let i := Classical.choice (inferInstance : Nonempty I)
    obtain ⟨w,hwv,hw⟩ := (hV.countable.dense_compl ℝ).exists_mem_open isOpen_interior
      (jordanPieceTopology _ (hp i)).2.1
    exact ⟨w,⟨interior_mono (hh i) hw,hwv⟩,mem_iUnion.mpr ⟨i,interior_subset hw⟩⟩
  · intro x hx hxG
    have hxo : x∉V₀ := fun h => hx.2 (Or.inl h)
    have hxb : x∉B := fun h => hx.2 (Or.inr h)
    obtain ⟨r,hr,a,ha'⟩ := hregular x ⟨hpoly ▸ hxG,hxb⟩
    obtain ⟨i,j,hij,hi,hj⟩ := hpairs x hxG hx.1 hxo
    apply cover_at_linear_edge G P (fun k => (jordanPieceTopology _ (hp k)).2.2.2.1)
      hsub ha hdis hD hij (Or.inl hi) (Or.inl hj) hr a
    intro y hy
    rw [hpoly]
    exact ha' y hy

end CurvedJ3.PolyReplace
#print axioms CurvedJ3.PolyReplace.exact_host_of_physical_edges
