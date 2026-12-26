import RegularJordan.ActualCapFull
import RegularJordan.HostCorners
import JordanDissection.PolygonalVolume
import JordanDissection.PolygonalRegularHosts
import PortedPolygonal.Chunk008

/-! The external input is solely the canonical adjacent-side description
of an explicit convex regular polygon (not the dissection bound). It
takes no hypothesis about any material piece. -/
set_option autoImplicit false
noncomputable section
namespace RegularJordan.ActualRegularSides
open CurvedDudeney RegularPolygonJordan Set
open JordanDissection.PolygonalCoordinates
open scoped Classical
local notation "RHvertex" => PolygonDissection.Research.RowGraph.RegularHull.vertex
local notation "RHpolygon" => PolygonDissection.Research.RowGraph.RegularHull.polygon
-- PolygonDissection.Research.RowGraph.RegularHull
local notation "PDnext" => PolygonDissection.ProblemStatement.next
-- PolygonDissection.ProblemStatement

def marks (c u : ℂ) (n : ℕ) : Finset CurvedDudeney.Plane := Finset.univ.image (vertex c u n)

theorem rim_eq (c : ℂ) {u : ℂ} {n : ℕ} (hu : u≠0) (hn : 3≤n) :
    frontier (host c u n) = ⋃ i : Fin n, segment ℝ (vertex c u n i) (vertex c u n (PDnext i)) := by
  apply Set.image_injective.mpr coords.injective
  rw [coords.image_frontier,coords_host,PolygonDissection.Research.RowGraph.RegularHull.frontier_eq c hu hn,Set.image_iUnion]
  congr 1
  funext i
  exact (coords_segment (vertex c u n i) (vertex c u n (PDnext i))).symm

theorem sides (c : ℂ) {u : ℂ} {n : ℕ} (hu : u≠0) (hn : 3≤n) :
    ∀ x∈frontier (host c u n), ∃ p∈marks c u n, ∃ q∈marks c u n,
      p≠q ∧ segment ℝ p q⊆frontier (host c u n) ∧ x∈segment ℝ p q := by
  rw [rim_eq c hu hn]
  rintro x hx
  obtain ⟨i,hi⟩ := mem_iUnion.mp hx
  refine ⟨_,Finset.mem_image_of_mem _ (Finset.mem_univ i),
    _,Finset.mem_image_of_mem _ (Finset.mem_univ (PDnext i)),
    (vertex_injective c hu n).ne (PolygonDissection.SimplePolygonLocal.next_ne_self hn i).symm,
    fun _ hx => mem_iUnion.mpr ⟨i,hx⟩,hi⟩

abbrev bothMarks := ActualSlots.Cap.regularMarks

theorem common_endpoint (c : ℂ) {u : ℂ} {n : ℕ} (hu : u≠0) (hn : 3≤n)
    {i j : Fin n} (ne : i≠j) {x : CurvedDudeney.Plane}
    (hi : x∈segment ℝ (vertex c u n i) (vertex c u n (PDnext i)))
    (hj : x∈segment ℝ (vertex c u n j) (vertex c u n (PDnext j))) :
    x=vertex c u n i ∨ x=vertex c u n (PDnext i) := by
  let side (k : Fin n) := segment ℝ (vertex c u n k) (vertex c u n (PDnext k))
  have xy (k : Fin n) {x : CurvedDudeney.Plane} (hx : x∈side k) :
      coords x∈PolygonDissection.ProblemStatement.edge (RHvertex c u n) k := by
    change coords x∈segment ℝ _ _
    rw [← coords_vertex,← coords_vertex,←coords_segment]
    exact Set.mem_image_of_mem _ hx
  obtain h|h := PolygonDissection.Research.RowGraph.RegularHull.common_endpoint hu hn ne (xy i hi) (xy j hj)
  · exact Or.inl (coords.injective (h.trans (coords_vertex _ _ _ _).symm))
  · exact Or.inr (coords.injective (h.trans (coords_vertex _ _ _ _).symm))

theorem side_inter_subsingleton (c : ℂ) {u : ℂ} {n : ℕ} (hu : u≠0) (hn : 3≤n)
    {i j : Fin n} (ne : i≠j) :
    (segment ℝ (vertex c u n i) (vertex c u n (PDnext i)) ∩
      segment ℝ (vertex c u n j) (vertex c u n (PDnext j))).Subsingleton := by
  let side (k : Fin n) := segment ℝ (vertex c u n k) (vertex c u n (PDnext k))
  have hsub : side i ∩ side j ⊆ {vertex c u n i,vertex c u n (PDnext i)} := by
    intro x hx
    exact common_endpoint c hu hn ne hx.1 hx.2
  have finite : (side i ∩ side j).Finite := ((Set.finite_singleton _).insert _).subset hsub
  have convex : Convex ℝ (side i ∩ side j) := (convex_segment _ _).inter (convex_segment _ _)
  exact convex.isPreconnected.isDiscrete_iff_subsingleton.mp finite.isDiscrete

theorem corner_rim (c u : ℂ) (n : ℕ) (i : Fin n) :
    vertex c u n i∈frontier (host c u n) := by
  have h := vertex_extreme c u n i
  exact ⟨subset_closure h.1,fun hi => Set.disjoint_left.mp (disjoint_interior_extremePoints _) hi h⟩

theorem marks_rim (c u e v : ℂ) {m n : ℕ}
    {D : Dissection (host c u m) (host e v n) 3} (d : Dynamics.System D) (b : Bool) :
    ∀ x∈bothMarks c u e v m n b,x∈ActualSlots.Cap.rim d b := by
  cases b
  · rintro x hx
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
    exact corner_rim _ _ _ i
  · rintro x hx
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
    exact corner_rim _ _ _ i

theorem marked_sides (c u e v : ℂ) {m n : ℕ}
    (hu : u≠0) (hv : v≠0) (hm : 3 ≤ m) (hn : 3≤n)
    {D : Dissection (host c u m) (host e v n) 3} (d : Dynamics.System D) :
    ∀ b, ActualSlots.Cap.Sides d (bothMarks c u e v m n) b := by
  intro b
  cases b
  · exact sides c hu hm
  · exact sides e hv hn

#print axioms rim_eq
#print axioms side_inter_subsingleton
#print axioms marked_sides
end RegularJordan.ActualRegularSides
