import RegularJordan.PolyGuard
import RegularJordan.PolyLinear
import CurvedDudeney.Alpha.Transport

/-!
# One-host exactness for a simultaneous matched polygonal redrawing

The inputs are checks on the **new boundaries only**: actual labeled
cycles, their finite segment arrangement, local double incidence of
interior edges, and an escape guard for the fixed test point on each
nonincident open physical edge. The theorem fills the Jordan curves,
proving the exact closed union and disjoint interiors. These global
conclusions, and their off-graph multiplicity version, are not inputs.

Use `compact_exterior_guard` in the original drawing and choose the
open tube constraints to avoid the finitely many labeled guards. A
single physical edge may have many primitive straight segments. Only
one exterior marker per *physical* edge and unrelated owner is needed.
-/
noncomputable section
open Set Metric CurvedDudeney CurvedDudeney.Alpha
namespace CurvedJ3.PolyReplace

/-- The actual replacement disk determined by its new Jordan boundary. -/
def filled (C : Set Plane) : Set Plane := C ∪ jordanInside C

theorem filled_jordan {C : Set Plane} (h : IsJordanCurve C) : IsJordanPiece (filled C) :=
  ⟨C,h,rfl⟩

theorem filled_frontier {C : Set Plane} (h : IsJordanCurve C) : frontier (filled C)=C := by
  unfold filled
  rw [jordanInside_eq_upstream,frontier_closedCell (jordan_separates h)]

/-- The original piece isometry transports the **whole** new disk as
soon as it transports the assembled boundary. Reflections are allowed. -/
theorem filled_transport (g : Plane ≃ᵢ Plane) {A B : Set Plane} (h : g '' A=B) :
    g '' filled A = filled B := by
  change g.toHomeomorph '' (A ∪ jordanInside A) = B ∪ jordanInside B
  rw [image_union,homeomorph_image_inside]
  exact congrArg (fun z => z ∪ jordanInside z) h

/-- A finite check on the two new physical drawings may use this
one-host result independently on each. The curves are already true
Jordan curves (for example by `finite_redrawing_homeo`); their
interiors have *not* been identified with faces in the assumptions. -/
theorem exact_one_host_of_undirected_drawing {I E F : Type*} [Finite I] [Nonempty I] [Finite E]
    (H : Set Plane) (hcov : Convex ℝ H) (hcomp : IsCompact H) (hinter : (interior H).Nonempty)
    (hhost : IsJordanPiece H) (C : I → Set Plane) (hC : ∀ i, IsJordanCurve (C i))
    (hneq : Pairwise fun i j => C i ≠ C j)
    (a b : E → Plane) (hseg : ∀ e, a e ≠ b e) (G : Set Plane)
    (hgraph : G = ⋃ e, segment ℝ (a e) (b e)) (hcycles : G = ⋃ i, C i) (hG : G ⊆ H)
    (hxseg : ∀ e f, e ≠ f → Disjoint (openSegment ℝ (a e) (b e)) (segment ℝ (a f) (b f)))
    (hpair : ∀ e, Disjoint (openSegment ℝ (a e) (b e)) (interior H) ∨
      ∃ i j, i ≠ j ∧ segment ℝ (a e) (b e) ⊆ C i ∧ segment ℝ (a e) (b e) ⊆ C j)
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
  let V := range a ∪ range b
  have hV : V.Finite := (finite_range a).union (finite_range b)
  obtain ⟨hcon,hdense⟩ := punctured_convex_host hcov hcomp hinter hV
  refine ⟨exact_cover_from_nonvertex_neighborhoods H G V P hclosed hh hsub hdense hcon ?_ ?_,hdis⟩
  · let i := Classical.choice (inferInstance : Nonempty I)
    obtain ⟨w,hwv,hw⟩ := (hV.countable.dense_compl ℝ).exists_mem_open isOpen_interior
      (jordanPieceTopology _ (hp i)).2.1
    exact ⟨w,⟨interior_mono (hh i) hw,hwv⟩,mem_iUnion.mpr ⟨i,interior_subset hw⟩⟩
  · intro x hx hxG
    obtain ⟨e,he⟩ := mem_iUnion.mp (hgraph ▸ hxG)
    have hxa : a e ≠ x := fun h => hx.2 (Or.inl ⟨e,h⟩)
    have hxb : b e ≠ x := fun h => hx.2 (Or.inr ⟨e,h⟩)
    have hxo := mem_openSegment_of_ne_left_right hxa hxb he
    have hreject (f : E) (hf : f ≠ e) (hm : x ∈ segment ℝ (a f) (b f)) : False :=
      Set.disjoint_left.mp (hxseg e f hf.symm) hxo hm
    obtain ⟨r,hr,hl⟩ := finite_segments_local_line a b e (hseg e) hxo hreject
    rcases hpair e with h | ⟨i,j,hij,hi,hj⟩
    · exact (Set.disjoint_left.mp h hxo hx.1).elim
    · apply cover_at_linear_edge G P (fun k => (jordanPieceTopology _ (hp k)).2.2.2.1)
        hsub ha hdis hD hij (Or.inl (hi he)) (Or.inl (hj he)) hr (lineFunctional (b e-a e))
      intro y hy; rw [hgraph]; exact hl y hy

end CurvedJ3.PolyReplace
#print axioms CurvedJ3.PolyReplace.exact_one_host_of_undirected_drawing
#print axioms CurvedJ3.PolyReplace.filled_transport
