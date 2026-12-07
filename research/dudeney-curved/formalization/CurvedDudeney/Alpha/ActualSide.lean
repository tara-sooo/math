import CurvedDudeney.Alpha.LocalSides

set_option autoImplicit false
noncomputable section
namespace CurvedDudeney.Alpha
open Set unitInterval

/-- The side chosen by the genuine interior agrees near the vertex
with precisely one of the two crosscut interiors. The circle is not
assumed to avoid the rest of the original Jordan curve. -/
theorem crosscut_actual_side {K C P A B : Set Plane} {x p q : Plane}
    (hK : IsJordanPiece K) (hC : IsJordanCurve C)
    (hP : Schoenflies.IsArcBetween P p q) (hp : p ∈ C) (hq : q ∈ C)
    (hin : P \ {p,q} ⊆ Schoenflies.inside C)
    (hAB : Schoenflies.IsCutPair C p q A B)
    (hxP : x ∈ P) (hxp : x ≠ p) (hxq : x ≠ q)
    (hxK : x ∈ frontier K)
    (hlocal : ∃ δ : ℝ, 0 < δ ∧
      frontier K ∩ Metric.ball x δ = P ∩ Metric.ball x δ) :
    ∃ e : ℝ, 0 < e ∧
      (interior K ∩ Metric.ball x e =
        Schoenflies.inside (A ∪ P) ∩ Metric.ball x e ∨
       interior K ∩ Metric.ball x e =
        Schoenflies.inside (B ∪ P) ∩ Metric.ball x e) := by
  have hxI := hin ⟨hxP,by simpa only [mem_insert_iff,mem_singleton_iff,not_or] using And.intro hxp hxq⟩
  have hmeet (z : Plane) (hz : z ∈ P) (hzC : z ∈ C) : z = p ∨ z = q := by
    by_contra hn
    exact (hin ⟨hz,by simpa only [mem_insert_iff,mem_singleton_iff] using hn⟩).1 hzC
  have hJA : IsJordanCurve (A ∪ P) :=
    jordanCurve_iff_upstream.mpr (Schoenflies.IsJordanCurve.of_two_arcs
      hAB.fst hP.reverse (fun z hz hz' => hmeet z hz' (hAB.fst_subset hz)))
  let U := Schoenflies.inside (A ∪ P)
  let V := Schoenflies.inside (B ∪ P)
  let L := (A ∪ P) ∪ U
  have hL : IsJordanPiece L := ⟨A ∪ P,hJA,rfl⟩
  have hLfr : frontier L = A ∪ P := frontier_closedCell (jordan_separates hJA)
  have hLint : interior L = U := interior_closedCell (jordan_separates hJA)
  obtain ⟨hcover,hd,_,_,_,_,_,_⟩ :=
    arbitrary_crosscut_regions hC hP hp hq hin hAB
  obtain ⟨δ,hδ,heq⟩ := hlocal
  obtain ⟨ρ,hρ,hball⟩ := Metric.isOpen_iff.mp (jordan_separates hC).isOpen_inside x hxI
  have hsmall : Metric.ball x (min δ ρ) ⊆ Schoenflies.inside C :=
    (Metric.ball_subset_ball (min_le_right _ _)).trans hball
  have hKfr : frontier K ∩ Metric.ball x (min δ ρ) = P ∩ Metric.ball x (min δ ρ) := by
    apply subset_antisymm
    · rintro y ⟨hy,hyb⟩
      exact ⟨(heq.le ⟨hy,Metric.ball_subset_ball (min_le_left _ _) hyb⟩).1,hyb⟩
    · rintro y ⟨hy,hyb⟩
      exact ⟨(heq.ge ⟨hy,Metric.ball_subset_ball (min_le_left _ _) hyb⟩).1,hyb⟩
  have hLfr' : frontier L ∩ Metric.ball x (min δ ρ) = P ∩ Metric.ball x (min δ ρ) := by
    rw [hLfr]
    apply subset_antisymm
    · rintro y ⟨hy,hyb⟩
      exact ⟨hy.resolve_left (fun ha => (hsmall hyb).1 (hAB.fst_subset ha)),hyb⟩
    · exact inter_subset_inter_left _ subset_union_right
  have hxL : x ∈ frontier L := by rw [hLfr]; exact Or.inr hxP
  have htK := jordanPieceTopology K hK
  have htL := jordanPieceTopology L hL
  obtain ⟨e,he,hes,hsides⟩ := local_frontier_sides
    htK.1.isClosed htL.1.isClosed htK.2.2.2.1 htL.2.2.2.1 hxK hxL
    hP hAB.fst.reverse (fun z hz ha => hmeet z hz (hAB.fst_subset ha))
    hxP hxp hxq (lt_min hδ hρ) hKfr hLfr'
  refine ⟨e,he,?_⟩
  rcases hsides with hs | hs
  · exact Or.inl (hs.trans (by rw [hLint]))
  · right
    rw [hs]
    apply subset_antisymm
    · rintro y ⟨hy,hyb⟩
      have hyI := hsmall (Metric.ball_subset_ball hes hyb)
      have hyP : y ∉ P := fun hh => hy (Or.inl (Or.inr hh))
      have hyUV : y ∈ U ∪ V := hcover.le ⟨hyI,hyP⟩
      exact ⟨hyUV.resolve_left (fun hh => hy (Or.inr hh)),hyb⟩
    · rintro y ⟨hy,hyb⟩
      have hyI := hsmall (Metric.ball_subset_ball hes hyb)
      have hyP := (hcover.ge (Or.inr hy)).2
      refine ⟨?_,hyb⟩
      intro h
      rcases h with (ha | hp') | hu
      · exact hyI.1 (hAB.fst_subset ha)
      · exact hyP hp'
      · exact disjoint_left.mp hd hu hy

/-- An independent branch, starting on the actual exterior and avoiding
the truncated crosscut, exits on the complementary boundary arc.
The whole open branch is connected; later returns of the original
untruncated boundaries play no role. -/
theorem crosscut_other_exit {K C P A B Q : Set Plane} {x p q z : Plane}
    (hC : IsJordanCurve C) (hP : Schoenflies.IsArcBetween P p q)
    (hp : p ∈ C) (hq : q ∈ C)
    (hin : P \ {p,q} ⊆ Schoenflies.inside C)
    (hAB : Schoenflies.IsCutPair C p q A B)
    (hQ : Schoenflies.IsArcBetween Q x z) (hz : z ∈ C)
    (hQin : Q \ {x,z} ⊆ Schoenflies.inside C)
    (hQP : Q ∩ P ⊆ {x}) (hQout : Disjoint Q (interior K))
    {e : ℝ} (he : 0 < e)
    (hside : interior K ∩ Metric.ball x e =
      Schoenflies.inside (A ∪ P) ∩ Metric.ball x e) :
    z ∈ B := by
  obtain ⟨hc,_,_,_,_,hcomp,_,hcl⟩ :=
    arbitrary_crosscut_regions hC hP hp hq hin hAB
  let T := Q \ {x,z}
  have hsub : T ⊆ Schoenflies.inside C \ P := by
    intro y hy
    refine ⟨hQin hy,?_⟩
    intro hyP
    exact hy.2 (Or.inl (hQP ⟨hy.1,hyP⟩))
  obtain ⟨y,hy,hyd⟩ := Metric.mem_closure_iff.mp hQ.left_mem_closure_diff e he
  have hyb : y ∈ Metric.ball x e := Metric.mem_ball.mpr (by rwa [dist_comm])
  have hyV : y ∈ Schoenflies.inside (B ∪ P) := by
    have h := hc.le (hsub hy)
    exact h.resolve_left (fun hu => disjoint_left.mp hQout hy.1 (hside.ge ⟨hu,hyb⟩).1)
  have hT : T ⊆ Schoenflies.inside (B ∪ P) := by
    rw [← hcomp y hyV]
    exact hQ.isPreconnected_diff.subset_connectedComponentIn hy hsub
  have hzcl := closure_mono hT hQ.right_mem_closure_diff
  exact hcl.le ⟨hzcl,hz⟩

/-- Any Euclidean circle of positive radius is Jordan, and its bounded
inside is exactly its open ball. -/
theorem ball_circle_geometry (x : Plane) {r : ℝ} (hr : 0 < r) :
    IsJordanCurve (Metric.sphere x r) ∧
      Schoenflies.inside (Metric.sphere x r) = Metric.ball x r := by
  have hJ : IsJordanPiece (Metric.closedBall x r) :=
    Eta.convexJordan _ (convex_closedBall x r) (isCompact_closedBall x r)
      ⟨x,Metric.ball_subset_interior_closedBall (Metric.mem_ball_self hr)⟩
  have hf := (jordanPieceTopology _ hJ).2.2.2.2
  have hi := (piece_frontier_inside hJ).2
  rw [frontier_closedBall x (ne_of_gt hr)] at hf hi
  rw [interior_closedBall x (ne_of_gt hr)] at hi
  exact ⟨hf,hi.symm⟩

/-- A certificate of the actual side for the two first-exit flags.
The two circular arcs retain their original carriers and labels. -/
theorem firstExit_actual_side {D : Three} {c : Placement} {x : Plane}
    {i : Fin 3} {r : ℝ} (G : BoundaryGerms D c x i)
    (E : FirstExit G.incoming r) (F : FirstExit G.outgoing r) :
    ∃ A B : Set Plane, Schoenflies.IsCutPair (Metric.sphere x r) E.point F.point A B ∧
      ∃ e : ℝ, 0 < e ∧ interior (D.placed c i) ∩ Metric.ball x e =
        Schoenflies.inside (A ∪
          (arcPrefix G.incoming E.parameter ∪ arcPrefix G.outgoing F.parameter)) ∩
            Metric.ball x e := by
  let P := arcPrefix G.incoming E.parameter ∪ arcPrefix G.outgoing F.parameter
  obtain ⟨hC,hI⟩ := ball_circle_geometry x E.radius_pos
  obtain ⟨hP,hin⟩ := firstExit_pair_crosscut G E F
  have hE : E.point ∈ Metric.sphere x r := by
    have hd := E.distance
    rw [G.incomingStart] at hd
    exact Metric.mem_sphere.mpr hd
  have hF : F.point ∈ Metric.sphere x r := by
    have hd := F.distance
    rw [G.outgoingStart] at hd
    exact Metric.mem_sphere.mpr hd
  have hxP : x ∈ P := Or.inl ⟨0,⟨le_rfl,unitInterval.nonneg'⟩,G.incomingStart⟩
  have hxp : x ≠ E.point := by
    intro h
    exact firstExit_ne_start E (h.symm.trans G.incomingStart.symm)
  have hxq : x ≠ F.point := by
    intro h
    exact firstExit_ne_start F (h.symm.trans G.outgoingStart.symm)
  have hne : E.point ≠ F.point := by
    intro h
    have hmeet : E.point ∈ G.incoming.carrier ∩ G.outgoing.carrier :=
      ⟨⟨E.parameter,rfl⟩,⟨F.parameter,h.symm⟩⟩
    exact hxp (G.meet.le hmeet).symm
  obtain ⟨A,B,hAB⟩ := Schoenflies.exists_isCutPair (jordanCurve_iff_upstream.mp hC) hE hF hne
  have hxK : x ∈ frontier (D.placed c i) := by
    rw [← G.incomingStart]
    exact G.incomingBoundary (arc_start_mem G.incoming)
  have hin' : P \ {E.point,F.point} ⊆ Schoenflies.inside (Metric.sphere x r) := by
    rw [hI]
    exact hin
  obtain ⟨e,he,hs | hs⟩ := crosscut_actual_side (placedJordan D c i) hC hP hE hF
    hin' hAB hxP hxp hxq hxK (firstExit_pair_boundary_germ G E F)
  · exact ⟨A,B,hAB,e,he,hs⟩
  · exact ⟨B,A,hAB.symm,e,he,hs⟩

end CurvedDudeney.Alpha
