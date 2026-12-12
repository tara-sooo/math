import CurvedDudeney.Direct.WholeSides

/-!
Recognize exterior bands by their endpoints. On a triangle side with
at most one junction, every gap touches a tip. On the square, a gap of
side length is the entire side and has no junction in its interior.
-/

set_option autoImplicit false
noncomputable section
namespace CurvedDudeney.Direct.Carrier
open Set Beta
variable {D : Three} {I : Incidence D} {F : Skeleton I}
  {a b : Occ F} {G : Finset (Band (Occ F))}

theorem outer_unique (J : IncidenceGeometry I) (S : SkeletonCertificate F)
    (out : a ∈ (layout F).outer) (same : a.1 = b.1) (eq : closedBand a = closedBand b) :
    a = b := by
  let x : Pt F := ⟨a, len a.2 / 2, half_pos (pos a.2), half_lt_self (pos a.2)⟩
  have ax : loc x ∈ closedBand a := loc_mem x
  have bx := eq.le ax
  have ext := (outer_iff _).mp out ax
  have own : owner a = owner b := by
    have hb := owner_at b bx
    rw [show phase b = phase a from congrArg phaseOfBit same.symm] at hb
    by_contra ne
    exact (exterior_regular J x ext).2
      ((J.junctionExact _ _).mpr ⟨ext, two_owners (owner_at a ax) hb ne⟩)
  have left : chart a 0 ∈ closedBand a := ⟨0, ⟨le_rfl, (pos _).le⟩, rfl⟩
  have right : chart a (len a.2) ∈ closedBand a := ⟨_, ⟨(pos _).le, le_rfl⟩, rfl⟩
  exact label_eq S same own (common_line _ _ ((chart_inj a).ne (pos a.2).ne)
    (mem_range_self _) (mem_range_self _) (image_subset_range _ _ (eq.le left))
    (image_subset_range _ _ (eq.le right))) ⟨_, ax, bx⟩

theorem triangle_tip (U : ExteriorFacts D) (J : IncidenceGeometry I)
    (S : SkeletonCertificate F) (T : Sides .source 3)
    (one : ∀ i s t, T.edge i s ∈ J.junctions .source → T.edge i t ∈ J.junctions .source →
      T.edge i s = T.edge i t)
    (out : a ∈ (layout F).outer) (bit : a.1 = false) :
    ∃ t, (t = 0 ∨ t = len a.2) ∧ OuterCorner .source (chart a t) := by
  obtain ⟨g, gap, eq⟩ := Sides.outer_gap (b := false) T U J S out bit
  have tip : ∃ s, (s = g.lo ∨ s = g.hi) ∧ OuterCorner .source (T.edge g.label s) := by
    rcases T.ends gap _ (.inl rfl) with h | x
    · exact ⟨_, .inl rfl, h⟩
    rcases T.ends gap _ (.inr rfl) with h | y
    · exact ⟨_, .inr rfl, h⟩
    exact (gap.positive.ne (T.inj _ (one _ _ _ x y))).elim
  obtain ⟨s, hs, hc⟩ := tip
  rcases Sides.endpoint (b := false) T gap bit eq.le hs with e | e
  · exact ⟨_, .inl rfl, e ▸ hc⟩
  · exact ⟨_, .inr rfl, e ▸ hc⟩

def Blocked (J : IncidenceGeometry I) (i : Fin 4) :=
  ∃ t ∈ Ioo 0 equalAreaSide, sqEdge i t ∈ J.junctions .target

theorem square_full (U : ExteriorFacts D) (J : IncidenceGeometry I)
    (S : SkeletonCertificate F) (Q : Sides .target 4)
    (edge : Q.edge = sqEdge) (width : Q.width = equalAreaSide)
    (out : a ∈ (layout F).outer) (bit : a.1 = true) (length : len a.2 = equalAreaSide) :
    ∃ i, WholeSide (initial F) i a ∧ ¬ Blocked J i := by
  obtain ⟨g, gap, eq⟩ := Sides.outer_gap (b := true) Q U J S out bit
  have sub : Ioo g.lo g.hi ⊆ Ioo 0 equalAreaSide := by
    rw [← width]
    exact fun _ h => (gap.filled _ h.1 h.2).1
  have cl := closure_mono sub
  rw [closure_Ioo gap.positive.ne, closure_Ioo side_pos.ne] at cl
  have lo := (cl (left_mem_Icc.mpr gap.positive.le)).1
  have hi := (cl (right_mem_Icc.mpr gap.positive.le)).2
  unfold Sides.arc at eq
  rw [edge] at eq
  have far : equalAreaSide ≤ g.hi - g.lo := by
    obtain ⟨s, hs, es⟩ := eq.ge (show chart a 0 ∈ closedBand a from
      ⟨0, ⟨le_rfl, (pos _).le⟩, rfl⟩)
    obtain ⟨t, ht, et⟩ := eq.ge (show chart a (len a.2) ∈ closedBand a from
      ⟨_, ⟨(pos _).le, le_rfl⟩, rfl⟩)
    have dist := square_dist g.label t s
    rw [et, es, chart_dist, sub_zero, abs_of_pos (pos _), length] at dist
    rw [dist, abs_le]
    constructor <;> linarith [hs.1, hs.2, ht.1, ht.2]
  have l : g.lo = 0 := by linarith
  have h : g.hi = equalAreaSide := by linarith
  rw [l, h] at eq
  refine ⟨g.label, ⟨bit, Finset.mem_map.mpr ⟨a, out, rfl⟩, eq.symm⟩, ?_⟩
  rintro ⟨t, ht, hj⟩
  have free := (gap.filled t (l.symm ▸ ht.1) (h.symm ▸ ht.2)).2
  rw [edge] at free
  exact free hj

theorem WholeSide.tips {i : Fin 4} (h : WholeSide G i a) {s : ℝ}
    (hs : s = 0 ∨ s = len a.2) : OuterCorner .target (chart a s) := by
  obtain ⟨t, ht, et⟩ := h.2.2.le (show chart a 0 ∈ closedBand a from
    ⟨0, ⟨le_rfl, (pos _).le⟩, rfl⟩)
  obtain ⟨v, hv, ev⟩ := h.2.2.le (show chart a (len a.2) ∈ closedBand a from
    ⟨_, ⟨(pos _).le, le_rfl⟩, rfl⟩)
  have eq := square_dist i v t
  rw [ev, et, chart_dist, sub_zero, abs_of_pos (pos _), h.length] at eq
  have tip (u : ℝ) (hu : u = 0 ∨ u = equalAreaSide) :
      OuterCorner .target (sqEdge i u) := by
    fin_cases i <;> simp [OuterCorner, hu]
  rcases hs with rfl | rfl
  · rw [← et]
    apply tip
    rcases le_total v t with e | e
    · rw [abs_of_nonpos (sub_nonpos.mpr e)] at eq
      exact .inr (by linarith [hv.1, ht.2])
    · rw [abs_of_nonneg (sub_nonneg.mpr e)] at eq
      exact .inl (by linarith [ht.1, hv.2])
  · rw [← ev]
    apply tip
    rcases le_total v t with e | e
    · rw [abs_of_nonpos (sub_nonpos.mpr e)] at eq
      exact .inl (by linarith [hv.1, ht.2])
    · rw [abs_of_nonneg (sub_nonneg.mpr e)] at eq
      exact .inr (by linarith [ht.1, hv.2])

end CurvedDudeney.Direct.Carrier
