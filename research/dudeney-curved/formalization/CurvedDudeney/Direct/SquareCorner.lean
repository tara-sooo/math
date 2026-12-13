import CurvedDudeney.Direct.CornerSample

/-!
The initial sample at an endpoint of a whole square side. The second
arm comes from the adjacent side of the square. Convexity at a vertex
excludes the backward extension even from the whole square.
-/
set_option autoImplicit false
noncomputable section
namespace CurvedDudeney.Direct.Carrier
open Set Beta Filter Topology

private theorem square_angle {p x y : Plane} (tip : OuterCorner .target p)
    (hx : x ∈ square equalAreaSide) (hy : y ∈ square equalAreaSide) :
    dist x y ^ 2 ≤ dist x p ^ 2 + dist y p ^ 2 := by
  have coord {a b c : ℝ} (hc : c = 0 ∨ c = equalAreaSide)
      (ha : a ∈ Icc 0 equalAreaSide) (hb : b ∈ Icc 0 equalAreaSide) :
      0 ≤ (a-c)*(b-c) := by
    rcases hc with rfl | rfl
    · simpa using mul_nonneg ha.1 hb.1
    · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr ha.2) (sub_nonpos.mpr hb.2)
  rw [Eta.plane_dist_sq, Eta.plane_dist_sq, Eta.plane_dist_sq]
  nlinarith only [coord tip.1 ⟨hx.1, hx.2.1⟩ ⟨hy.1, hy.2.1⟩, coord tip.2 hx.2.2 hy.2.2]

private theorem square_arm {i : Fin 4} {p x : Plane} {r : ℝ} (tip : OuterCorner .target p)
    (hp : p ∈ squareSide i) (hx : x ∈ squareSide i) (hr : r ∈ Ioo 0 equalAreaSide)
    (dst : dist x p = r) :
    ∃ q ∈ frontier (square equalAreaSide), dist q p = r ∧ dist x q ^ 2 = 2 * r ^ 2 := by
  have axis : x 0 = p 0 ∨ x 1 = p 1 := by
    obtain ⟨t, _, rfl⟩ := hp
    obtain ⟨s, _, rfl⟩ := hx
    fin_cases i <;> simp
  have step (a : ℝ) (ha : a = 0 ∨ a = equalAreaSide) :
      ∃ b ∈ Icc 0 equalAreaSide, (b-a)^2 = r^2 := by
    rcases ha with rfl | rfl
    · exact ⟨r, Ioo_subset_Icc_self hr, by ring⟩
    · exact ⟨equalAreaSide-r, ⟨sub_nonneg.mpr hr.2.le, sub_le_self _ hr.1.le⟩, by ring⟩
  have bound (a : ℝ) (ha : a = 0 ∨ a = equalAreaSide) : a ∈ Icc 0 equalAreaSide := by
    rcases ha with rfl | rfl
    · exact left_mem_Icc.mpr side_pos.le
    · exact right_mem_Icc.mpr side_pos.le
  have e := Eta.plane_dist_sq x p
  rw [dst] at e
  rcases axis with same | same
  · obtain ⟨b, hb, eb⟩ := step _ tip.1
    have m := bound _ tip.2
    refine ⟨xy b (p 1), Eta.square_edge_frontier ⟨hb.1, hb.2, m⟩ (.inr (.inr tip.2)),
      Eta.nonneg_eq_of_sq_eq dist_nonneg hr.1.le ?_, ?_⟩
    all_goals simp only [Eta.plane_dist_sq, xy_zero, xy_one, same] at e ⊢
    all_goals nlinarith only [e, eb]
  · obtain ⟨b, hb, eb⟩ := step _ tip.2
    have m := bound _ tip.1
    refine ⟨xy (p 0) b, Eta.square_edge_frontier ⟨m.1, m.2, hb⟩ (tip.1.imp_right Or.inl),
      Eta.nonneg_eq_of_sq_eq dist_nonneg hr.1.le ?_, ?_⟩
    all_goals simp only [Eta.plane_dist_sq, xy_zero, xy_one, same] at e ⊢
    all_goals nlinarith only [e, eb]

variable {D : Three} {I : Incidence D} {F : Skeleton I}
  {J : IncidenceGeometry I} {S : SkeletonCertificate F}
  {u a : Occ F} {s : ℝ} {f : ℝ → Plane} {G : Finset (Band (Occ F))} {i : Fin 4}

theorem Trace.start_corner (tr : Trace J S u s 0 a f)
    (two : (J.junctions .target).card = 2) (hu : WholeSide G i u)
    (hs : s = 0 ∨ s = len u.2) : RightCorner (D.placed (phase a) (owner a)) a.1 f := by
  obtain ⟨label, start⟩ := tr.start
  subst a
  have p0 : f 0 ∈ closedBand u := by
    rw [start]
    exact ⟨s, by rcases hs with rfl | rfl <;> simp [(pos _).le], rfl⟩
  have tip : OuterCorner .target (f 0) := start.symm ▸ hu.tips hs
  have ph : phase u = .target := by rw [phase, hu.1]; rfl
  have own := owner_at u p0
  rw [ph] at own
  have ext : f 0 ∈ frontier (outerRegion .target) :=
    Eta.square_edge_frontier (Alpha.placedSubset D .target _
      (Alpha.frontierPlacedSubset D .target _ ((mem_actualOwners _ _ _ _).mp own)))
      (tip.1.imp_right Or.inl)
  have no : ¬ ExteriorJunction D .target (f 0) := by
    obtain ⟨x, y, _, sites, nx, ny, _⟩ := Eta.squareTwoJunctionsOpposite D I J two
    intro hj
    have mem : f 0 ∈ (↑(J.junctions .target) : Set Plane) := (J.junctionExact _ _).mpr hj
    rw [sites, mem_insert_iff, mem_singleton_iff] at mem
    exact mem.elim (fun e => nx (e ▸ tip)) (fun e => ny (e ▸ tip))
  obtain ⟨ρ, hρ, _, near⟩ := Alpha.exterior_sole_owner_near ext own no
  rw [ph, hu.1]
  filter_upwards [Ioo_mem_nhdsGT (lt_min (pos u.2) hρ)] with r hr
  have h : r ∈ Ioo 0 (len u.2) := ⟨hr.1, (lt_min_iff.mp hr.2).1⟩
  obtain ⟨x, lab, _, _, val⟩ := tr.follows r h
  change loc x = f r at val
  have mem := loc_mem x
  rw [lab, val] at mem
  have dist' : dist (f r) (f 0) = r := by
    rw [tr.metric.dist_eq, Real.dist_eq, sub_zero, abs_of_pos hr.1]
  obtain ⟨q, hq, d, right⟩ := square_arm tip (hu.2.2.le p0) (hu.2.2.le mem)
    (hu.length ▸ h) dist'
  refine ⟨⟨q, near ⟨hq, d.trans_lt (lt_min_iff.mp hr.2).2⟩, d, right⟩, fun _ back => ?_,
    fun h => by cases h⟩
  have fr := band_boundary _ mem
  rw [ph] at fr
  have le := square_angle tip
    (Alpha.placedSubset D .target _ (Alpha.frontierPlacedSubset D .target _ fr))
    (Alpha.placedSubset D .target _ back)
  rw [dist', tr.metric.dist_eq, tr.metric.dist_eq, Real.dist_eq, Real.dist_eq, sq_abs, sq_abs] at le
  nlinarith only [le, sq_pos_of_pos hr.1]

end CurvedDudeney.Direct.Carrier
