import RegularJordan.PolyCanonical
import RegularJordan.PolyExteriorMarker
import RegularJordan.PolyReserveCollars
import RegularJordan.PolyLinear
import RegularJordan.PolyOneHost
import RegularJordan.PolyFixedTraversal
import Schoenflies.Realization

/-! Approximate only one true old Jordan disk. There is no second
configuration, no finite holonomy, no pre-given orientation and no
winding number in the hypotheses. A compact path from a chosen exterior
marker is saved at each of the finitely many straight collars. -/
noncomputable section
open Set Metric CurvedDudeney CurvedDudeney.Alpha
namespace CurvedJ3.PolyReplace

theorem single_owner_retains_collars {E I : Type*} [Finite E] [Finite I]
    (P : Set Plane) (hp : IsJordanPiece P) (A : E→Arc)
    (cover : (⋃ e,(A e).carrier)=frontier P)
    (cross : ∀ e f,e≠f→∀ x∈(A e).carrier,x∈(A f).carrier→
      (x=(A e).start ∨ x=(A e).finish) ∧ (x=(A f).start ∨ x=(A f).finish))
    (edge : I→E) (x : I→Plane) (straight : ∀ i,(A (edge i)).IsStraight)
    (center : ∀ i,x i∈Beta.arcOpen (A (edge i))) :
    ∃ Q : Set Plane,IsJordanPiece Q ∧ Schoenflies.IsPolygonal (frontier Q) ∧
      (∃ h : ↥(frontier P) ≃ₜ ↥(frontier Q), ∀ i y,y∈(A (edge i)).carrier →
        ∀ hy : y∈frontier P,(h ⟨y,hy⟩).val=y) ∧
      ∀ i, Schoenflies.IsStraightAt (frontier Q) (x i) ∧
        ∃ r>0,∀ y∈ball (x i) r,y∈interior P ↔ y∈interior Q := by
  classical
  have old := jordanPieceTopology _ hp
  let A' (e : E) := (A e).carrier
  let d (i : I) := lineFunctional ((A (edge i)).finish-(A (edge i)).start)
  have row (e : E) : A' e⊆frontier P := (subset_iUnion A' e).trans cover.le
  have front (i : I) : x i∈frontier P := row _ (center i).1
  have op (i : I) : x i∈openSegment ℝ (A (edge i)).start (A (edge i)).finish := by
    apply mem_openSegment_of_ne_left_right
    · intro h; exact (center i).2 (Or.inl h.symm)
    · intro h; exact (center i).2 (Or.inr h.symm)
    · exact (straight i).le (center i).1
  have normal (i : I) : ∃ r>0,∀ y∈ball (x i) r,y∈A' (edge i) ↔ d i y=d i (x i) := by
    obtain ⟨r,hr,hn⟩ := finite_segments_local_line
      (fun _ : Unit => (A (edge i)).start) (fun _ => (A (edge i)).finish) ()
      (arc_start_ne_finish _) (op i) (by simp)
    refine ⟨r,hr,?_⟩
    have eq : A' (edge i)=segment ℝ (A (edge i)).start (A (edge i)).finish := straight i
    rw [eq]
    simpa only [iUnion_const,d] using hn
  choose cap cap_pos cap_line using normal
  have hnone (i : I) (e : E) (hne : e≠edge i) : x i∉A' e := fun hh =>
    (center i).2 (cross (edge i) e hne.symm (x i) (center i).1 hh).1
  obtain ⟨r,U,hr,hU,hkeep⟩ := reserve_frozen_collar_balls A'
    (fun e => (arc_upstream _).isArc.isClosed) x edge cap cap_pos hnone
  have identity (i : I) (y : Plane) (hy : y∈ball (x i) (r i)) :
      y∈frontier P ↔ d i y=d i (x i) := by
    rw [←cover]
    exact ((hkeep A' (fun e => (hU e).2) (fun _ => rfl) i y (ball_subset_closedBall hy)).2).trans
      (cap_line i y (ball_subset_ball (hr i).2 hy))
  have insideOld (i : I) : x i∈closure (interior P) := by
    rw [old.2.2.2.1]; exact old.1.isClosed.frontier_subset (front i)
  choose w hw wout wtest using fun i => choose_unsigned_collar_guard old.1.isClosed (front i)
    (insideOld i) (hr i).1 (d i) (identity i)
  obtain ⟨R,hR,inBall⟩ := old.1.isBounded.subset_ball_lt 0 (0 : Plane)
  let H := closedBall (0 : Plane) R
  have hH : IsJordanPiece H := Eta.convexJordan H (convex_closedBall _ _) (isCompact_closedBall _ _)
    ⟨0,interior_maximal ball_subset_closedBall isOpen_ball (mem_ball_self hR)⟩
  obtain ⟨z,hz⟩ := (jordan_exterior hH).2.1.nonempty
  have hzp : z∉P := fun hh => hz (ball_subset_closedBall (inBall hh))
  choose K hK hcon hm hfar havoid using fun i => compact_exterior_guard hp (wout i) hzp
  let V (e : E) := U e ∩ ball (0 : Plane) R ∩ ⋂ i,(K i)ᶜ
  have vo (e : E) : IsOpen (V e) := ((hU e).1.inter isOpen_ball).inter
    (isOpen_iInter_of_finite fun i => (hK i).isClosed.isOpen_compl)
  have vf (e : E) : (A e).carrier⊆V e := by
    intro y hy
    have yy := old.1.isClosed.frontier_subset (row e hy)
    exact ⟨⟨(hU e).2 hy,inBall yy⟩,mem_iInter.mpr (fun i h => disjoint_left.mp (havoid i) h yy)⟩
  obtain ⟨B,hB,bx,_,freeze,_⟩ := redraw_marked_actual_arcs A (fun _ => false)
    (fun e f n _ => cross e f n) V (fun _ => univ) vo (fun _ => isOpen_univ) vf (fun _ => subset_univ _)
  have crossB : ∀ e f,e≠f→∀ y∈B e,y∈B f→
      (y=(A e).start ∨ y=(A e).finish) ∧ (y=(A f).start ∨ y=(A f).finish) := by
    intro e f hn y he hf
    obtain ⟨i,j,hi,hj⟩ := bx e f hn rfl y he hf
    constructor
    · cases i
      · exact Or.inl hi
      · exact Or.inr hi
    · cases j
      · exact Or.inl hj
      · exact Or.inr hj
  let G := ⋃ e,B e
  have hG : IsJordanCurve G := redraw_actual_jordan_cycle A B (cover.symm ▸ old.2.2.2.2)
    (fun e => (hB e).2.1) cross crossB
  let Q := filled G
  have hQ : IsJordanPiece Q := filled_jordan hG
  have hfront : frontier Q=G := filled_frontier hG
  have hGH : G⊆H := by
    intro y hy
    obtain ⟨e,he⟩ := mem_iUnion.mp hy
    exact ball_subset_closedBall ((hB e).2.2 he).1.2
  have hQH := disk_stays_in_jordan_host hH hQ (hfront.le.trans hGH)
  have newGuard (i : I) : w i∉interior Q := by
    apply escaped_marker (w := w i) (z := z) (K := K i) _ (hcon i) (hm i) (hfar i) (fun h => hz (hQH h))
    rw [hfront]
    apply disjoint_left.mpr
    intro y hy hh
    obtain ⟨e,he⟩ := mem_iUnion.mp hh
    exact mem_iInter.mp ((hB e).2.2 he).2 i hy
  have gfixed := homeo_fixing_full_edges A B (fun e => (A e).IsStraight) freeze
    (fun e => (hB e).2.1) cross crossB
  obtain ⟨b,fixes⟩ := gfixed
  have hpG : Schoenflies.IsPolygonal G := polygonal_of_connected_finite_union B
    (fun e => (hB e).1) (fun e => ⟨_,(hB e).2.1.left_mem⟩) (jordanCurve_iff_upstream.mp hG).isConnected
  refine ⟨Q,hQ,hfront.symm ▸ hpG,?_,?_⟩
  · let k := (Homeomorph.setCongr cover.symm).trans (b.trans (Homeomorph.setCongr hfront.symm))
    exact ⟨k,fun i y hy hyy => fixes _ (straight i) _ hy _⟩
  · intro i
    have localB (y : Plane) (hy : y∈ball (x i) (r i)) : y∈frontier Q ↔ y∈A' (edge i) := by
      rw [hfront]
      exact (hkeep B (fun e y hy => ((hB e).2.2 hy).1.1)
        (fun j => freeze _ (straight j)) i y (ball_subset_closedBall hy)).1
    have xQ : x i∈frontier Q := (localB _ (mem_ball_self (hr i).1)).mpr (center i).1
    have qtop := jordanPieceTopology _ hQ
    have den : x i∈closure (interior Q) := by
      rw [qtop.2.2.2.1]; exact qtop.1.isClosed.frontier_subset xQ
    constructor
    · refine ⟨_,_,op i,r i,(hr i).1,?_⟩
      exact fun y hy => (straight i).le ((localB y hy.1).mp hy.2)
    · refine ⟨r i,(hr i).1,wtest i Q den ?_ (newGuard i)⟩
      exact fun y hy => (localB y hy).trans (cap_line i y (ball_subset_ball (hr i).2 hy))

end CurvedJ3.PolyReplace
#print axioms CurvedJ3.PolyReplace.single_owner_retains_collars
