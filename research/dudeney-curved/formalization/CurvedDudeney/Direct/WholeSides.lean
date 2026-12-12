import CurvedDudeney.Direct.PhysicalRows

/-!
In the exceptional six-pair case the refined bands are exactly the
original ones. Two opposite square sides occur as whole return bands.
-/

set_option autoImplicit false
noncomputable section
namespace CurvedDudeney.Direct.Carrier
open Set Beta DiskCount
open scoped Classical
variable {D : Three} {I : Incidence D} {F : Skeleton I}

theorem cover_eq_initial (J : IncidenceGeometry I) (S : SkeletonCertificate F)
    {G : Finset (Band (Occ F))}
    (cover : Band.Cover ((system J S).straight.points (system J S).matching.regular) G)
    (zero : (cuts J S).card = 0) : G = initial F := by
  have eq : (system J S).matching.regular = (system J S).matching.exterior := by
    funext x
    apply propext
    refine ⟨fun h => h.1, fun out => ⟨out, fun bad => ?_⟩⟩
    have mem : x ∈ cuts J S := by
      simpa only [cuts, Set.Finite.mem_toFinset] using
        (show x ∈ (system J S).matching.cuts from ⟨out, bad⟩)
    rw [Finset.card_eq_zero.mp zero] at mem
    exact Finset.notMem_empty _ mem
  rw [eq] at cover
  exact cover.unique (system J S).starting

def squareSide (i : Fin 4) := sqEdge i '' Icc 0 equalAreaSide

def WholeSide (G : Finset (Band (Occ F))) (i : Fin 4) (a : Occ F) :=
  a.1 = true ∧ (layout F).lines.whole a ∈ G ∧ closedBand a = squareSide i

private theorem square_dist (i : Fin 4) (s t : ℝ) :
    dist (sqEdge i s) (sqEdge i t) = |s-t| := by
  have e : dist (sqEdge i s) (sqEdge i t) ^ 2 = |s-t| ^ 2 := by
    rw [dist_eq_norm, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, sq_abs]
    fin_cases i <;> simp [PiLp.sub_apply]
  nlinarith [dist_nonneg (x := sqEdge i s) (y := sqEdge i t), abs_nonneg (s-t)]

theorem WholeSide.length {G : Finset (Band (Occ F))} {i : Fin 4} {a : Occ F}
    (h : WholeSide G i a) : len a.2 = equalAreaSide := by
  have compare {f g : ℝ → Plane} {u v : ℝ} (hu : 0 < u)
      (df : ∀ s t, dist (f s) (f t) = |s-t|) (dg : ∀ s t, dist (g s) (g t) = |s-t|)
      (le : f '' Icc 0 u ⊆ g '' Icc 0 v) : u ≤ v := by
    obtain ⟨s, hs, a⟩ := le ⟨u, ⟨hu.le, le_rfl⟩, rfl⟩
    obtain ⟨t, ht, b⟩ := le ⟨0, ⟨le_rfl, hu.le⟩, rfl⟩
    have eq := dg s t
    rw [a, b, df, sub_zero, abs_of_pos hu] at eq
    rw [eq, abs_le]
    constructor <;> linarith [hs.1, hs.2, ht.1, ht.2]
  exact le_antisymm (compare (pos _) (chart_dist a) (square_dist i) h.2.2.le)
    (compare side_pos (square_dist i) (chart_dist a) h.2.2.ge)

def OppositeBands (G : Finset (Band (Occ F))) :=
  ∃ a b : Occ F, a ≠ b ∧
    ((WholeSide G 0 a ∧ WholeSide G 1 b) ∨ (WholeSide G 2 a ∧ WholeSide G 3 b))

theorem opposite_bands (U : ExteriorFacts D) (J : IncidenceGeometry I)
    (S : SkeletonCertificate F)
    (edge : ∀ {p : Plane}, p ∈ square equalAreaSide →
      (p 0 = 0 ∨ p 0 = equalAreaSide ∨ p 1 = 0 ∨ p 1 = equalAreaSide) →
        p ∈ frontier (square equalAreaSide))
    {x y : Plane} (sites : (↑(J.junctions .target) : Set Plane) = {x,y})
    (across : (x 1 = 0 ∧ y 1 = equalAreaSide) ∨ (y 1 = 0 ∧ x 1 = equalAreaSide) ∨
      (x 0 = 0 ∧ y 0 = equalAreaSide) ∨ (y 0 = 0 ∧ x 0 = equalAreaSide)) :
    OppositeBands (initial F) := by
  let B := squareSides edge
  have whole (i : Fin 4) (free : ∀ t ∈ Ioo 0 equalAreaSide, sqEdge i t ∉ J.junctions .target) :
      ∃ a : Occ F, WholeSide (initial F) i a := by
    let g : Band (Fin 4) := ⟨i, 0, equalAreaSide⟩
    have gap : Band.Gap (B.regular J) g :=
      ⟨side_pos, fun t l r => ⟨⟨l, r⟩, free t ⟨l, r⟩⟩, fun h => lt_irrefl _ h.1.1,
        fun h => lt_irrefl _ h.1.2⟩
    obtain ⟨a, bit, eq⟩ := Sides.realize (b := true) B U S gap
    have out : a ∈ (layout F).outer := by
      rw [outer_iff, phase, bit, ← eq]
      exact Sides.arc_frontier (b := true) B gap
    exact ⟨a, bit, Finset.mem_map.mpr ⟨a, out, rfl⟩, eq.symm⟩
  have avoid (j : Fin 2) (e : (x j = 0 ∧ y j = equalAreaSide) ∨
      (y j = 0 ∧ x j = equalAreaSide)) (p : Plane) (hp : p j ∈ Ioo 0 equalAreaSide) :
      p ∉ J.junctions .target := by
    intro mem
    have dis : p = x ∨ p = y := sites.le mem
    rcases dis with rfl | rfl <;> rcases e with e | e <;> linarith [hp.1, hp.2, e.1, e.2]
  have diff (i j : Fin 4) (k : Fin 2)
      (left : ∀ t, sqEdge i t k = 0) (right : ∀ t, sqEdge j t k = equalAreaSide)
      {a b : Occ F} (ha : WholeSide (initial F) i a) (hb : WholeSide (initial F) j b) :
      a ≠ b := by
    rintro rfl
    have mem : sqEdge i 0 ∈ squareSide j := (ha.2.2.symm.trans hb.2.2).le
      ⟨0, ⟨le_rfl, side_pos.le⟩, rfl⟩
    obtain ⟨t, _, eq⟩ := mem
    exact side_pos.ne' ((right t).symm.trans ((congrArg (fun p : Plane => p k) eq).trans (left 0)))
  rcases or_assoc.symm.mp across with v | h
  · obtain ⟨a, ha⟩ := whole 2 (fun t ht => avoid 1 v _ (by simpa using ht))
    obtain ⟨b, hb⟩ := whole 3 (fun t ht => avoid 1 v _ (by simpa using ht))
    exact ⟨a, b, diff 2 3 0 (by simp) (by simp) ha hb, .inr ⟨ha, hb⟩⟩
  · obtain ⟨a, ha⟩ := whole 0 (fun t ht => avoid 0 h _ (by simpa using ht))
    obtain ⟨b, hb⟩ := whole 1 (fun t ht => avoid 0 h _ (by simpa using ht))
    exact ⟨a, b, diff 0 1 1 (by simp) (by simp) ha hb, .inl ⟨ha, hb⟩⟩

end CurvedDudeney.Direct.Carrier
