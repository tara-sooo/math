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
  simpa only [coords_vertex] using (coords_segment _ _).symm

theorem sides (c : ℂ) {u : ℂ} {n : ℕ} (hu : u≠0) (hn : 3≤n) :
    ∀ x∈frontier (host c u n), ∃ p∈marks c u n, ∃ q∈marks c u n,
      p≠q ∧ segment ℝ p q⊆frontier (host c u n) ∧ x∈segment ℝ p q := by
  rw [rim_eq c hu hn]
  rintro x hx
  obtain ⟨i,hi⟩ := mem_iUnion.mp hx
  refine ⟨_,Finset.mem_image_of_mem _ (Finset.mem_univ i),
    _,Finset.mem_image_of_mem _ (Finset.mem_univ (PDnext i)),
    (vertex_injective c hu n).ne (PolygonDissection.SimplePolygonLocal.next_ne_self hn i).symm,
    subset_iUnion _ i,hi⟩

abbrev bothMarks := ActualSlots.Cap.regularMarks

theorem corner_rim (c : ℂ) {u : ℂ} {n : ℕ} (hu : u≠0) (i : Fin n) :
    vertex c u n i∈frontier (host c u n) := by
  refine ⟨subset_closure (vertex_mem_host _ _ _ _),?_⟩
  intro h
  have k := interior_mono (host_in_circumdisk c u n) h
  rw [interior_closedBall _ (norm_ne_zero_iff.mpr hu)] at k
  exact (not_lt_of_eq (Metric.mem_sphere.mp (vertex_on_sphere c u n i))) (Metric.mem_ball.mp k)

theorem marks_rim (c u e v : ℂ) {m n : ℕ} (hu : u≠0) (hv : v≠0)
    {D : Dissection (host c u m) (host e v n) 3} (d : Dynamics.System D) (b : Bool) :
    ∀ x∈bothMarks c u e v m n b,x∈ActualSlots.Cap.rim d b := by
  cases b
  · rintro x hx
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
    exact corner_rim _ hu i
  · rintro x hx
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
    exact corner_rim _ hv i

theorem marked_sides (c u e v : ℂ) {m n : ℕ}
    (hu : u≠0) (hv : v≠0) (hm : 3≤m) (hn : 3≤n)
    {D : Dissection (host c u m) (host e v n) 3} (d : Dynamics.System D) :
    ∀ b, ActualSlots.Cap.Sides d (bothMarks c u e v m n) b := by
  intro b
  cases b
  · exact sides c hu hm
  · exact sides e hv hn

#print axioms rim_eq
#print axioms marked_sides
end RegularJordan.ActualRegularSides
