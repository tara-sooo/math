import RegularJordan.PolyFamily
import RegularJordan.PolyTrim
import Mathlib.Analysis.Normed.Affine.MazurUlam

/-! # Assembling moved polygonal middle arcs with radial ends

The round trims used by the simultaneous middle construction are
obtained from an actual parametrized arc and a metric radius. Distinct
assembled edges can meet only at a common original vertex. A round port
is allowed arbitrarily to approach the direction of its neighbor: only
the *distinctness of the actual cut points* matters, not a tangent or
positive angular separation in the original drawing.
-/

open Set Metric Schoenflies unitInterval

noncomputable section
namespace CurvedJ3.PolyReplace

/-- Construct the input to the middle construction from an actual old
curve. Its compactness, connectivity, and both one-point contacts are
proved here rather than being independent fields of the original curve. -/
def RoundTrim.toMiddle {f : ℝ → Plane} {r u v : ℝ}
    (h : RoundTrim f r u v) (hc : ContinuousOn f I) (hr : 0 < r)
    (hd : Disjoint (closedBall (f 0) r) (closedBall (f 1) r)) : RoundMiddle where
  K := f '' Icc u v
  compact := isCompact_Icc.image_of_continuousOn (hc.mono fun t ht =>
    ⟨h.left_mem.1.trans ht.1, ht.2.trans h.right_mem.2⟩)
  preconnected := isPreconnected_Icc.image f (hc.mono fun t ht =>
    ⟨h.left_mem.1.trans ht.1, ht.2.trans h.right_mem.2⟩)
  a := f 0
  b := f 1
  p := f u
  q := f v
  r := r
  s := r
  r_pos := hr
  s_pos := hr
  separate := hd
  p_mem := ⟨u,⟨le_rfl,h.ordered.le⟩,rfl⟩
  q_mem := ⟨v,⟨h.ordered.le,le_rfl⟩,rfl⟩
  p_sphere := h.left_dist
  q_sphere := h.right_dist
  only_p := by
    rintro _ ⟨t,ht,rfl⟩ hs
    exact congrArg f (le_antisymm
      (h.last t ⟨h.left_mem.1.trans ht.1,ht.2.trans h.right_mem.2⟩ hs) ht.1)
  only_q := by
    rintro _ ⟨t,ht,rfl⟩ hs
    exact congrArg f (le_antisymm ht.2
      (h.first t ⟨h.left_mem.1.trans ht.1,ht.2.trans h.right_mem.2⟩ hs))

theorem round_segment_subset {c p : Plane} {r : ℝ} (hr : 0 ≤ r)
    (hp : dist p c ≤ r) : segment ℝ c p ⊆ closedBall c r :=
  (convex_closedBall c r).segment_subset (mem_closedBall_self hr) hp

/-- At the distance of the port itself, a radial segment has just that port. -/
theorem radial_sphere_unique {c p z : Plane} {r : ℝ} (hr : 0 < r)
    (hp : dist p c = r) (hz : z ∈ segment ℝ c p) (hzr : dist z c = r) : z = p := by
  rw [segment_eq_image' ℝ c p] at hz
  obtain ⟨t,ht,rfl⟩ := hz
  have hnorm : ‖p-c‖ = r := by simpa only [dist_eq_norm] using hp
  rw [dist_eq_norm,show c + t • (p-c) - c = t • (p-c) by abel,
    norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1, hnorm] at hzr
  have hone : t=1 := by nlinarith
  change c + t • (p-c) = p
  rw [hone,one_smul]; abel

/-- Distinct radial segments with distinct ports on a common sphere
cannot coincide even partially away from their common center. -/
theorem distinct_round_radii {c p q z : Plane} {r : ℝ} (hr : 0 < r)
    (hp : dist p c = r) (hq : dist q c = r) (hne : p ≠ q)
    (hz : z ∈ segment ℝ c p) (hz' : z ∈ segment ℝ c q) : z = c := by
  rw [segment_eq_image' ℝ c p] at hz
  rw [segment_eq_image' ℝ c q] at hz'
  obtain ⟨t,ht,hzt⟩ := hz
  obtain ⟨s,hs,hzs⟩ := hz'
  have scale (x : Plane) (u : ℝ) (hu : 0 ≤ u) (h : c+u•(x-c)=z)
      (hx : dist x c = r) : dist z c = u*r := by
    rw [← h,dist_eq_norm,show c+u•(x-c)-c = u•(x-c) by abel,
      norm_smul,Real.norm_eq_abs,abs_of_nonneg hu,← dist_eq_norm,hx]
  have ht' := scale p t ht.1 hzt hp
  have hs' := scale q s hs.1 hzs hq
  have he : t=s := mul_right_cancel₀ hr.ne' (ht'.symm.trans hs')
  subst s
  by_cases hz0 : t=0
  · simpa [hz0] using hzt.symm
  · have hh : t • (p-c) = t • (q-c) := add_left_cancel (hzt.trans hzs.symm)
    exact (hne (sub_left_inj.mp ((smul_right_injective Plane hz0) hh))).elim

/-- Prepending and appending the old vertex radii yields an actual
simple polygonal edge, not a polygonal chain with possible loops. -/
theorem RoundMiddle.glue_radials (M : RoundMiddle) (t : List Plane)
    (hL : IsArcList (M.p :: t)) (ht : lastP M.p t = M.q)
    (hA : poly (M.p :: t) ∩ closedBall M.a M.r = {M.p})
    (hB : poly (M.p :: t) ∩ closedBall M.b M.s = {M.q}) :
    IsArcList (M.a :: M.p :: (t ++ [M.b])) ∧
    IsArcBetween (poly (M.a :: M.p :: (t ++ [M.b]))) M.a M.b ∧
    poly (M.a :: M.p :: (t ++ [M.b])) =
      segment ℝ M.a M.p ∪ (poly (M.p :: t) ∪ segment ℝ M.q M.b) := by
  have hap : M.a ≠ M.p := by
    intro e; have h := M.p_sphere; rw [← e,dist_self] at h; exact M.r_pos.ne h
  have hbq : M.b ≠ M.q := by
    intro e; have h := M.q_sphere; rw [← e,dist_self] at h; exact M.s_pos.ne h
  have hnear := round_segment_subset M.r_pos.le M.p_sphere.le
  have hfar : segment ℝ M.q M.b ⊆ closedBall M.b M.s := by
    rw [segment_symm]; exact round_segment_subset M.s_pos.le M.q_sphere.le
  have hPb : M.p ∈ poly (M.p :: t) := head_mem_poly (List.cons_ne_nil M.p t)
  have hQb : M.q ∈ poly (M.p :: t) := ht ▸ lastP_mem_poly M.p t
  have hMeet : segment ℝ M.q M.b ∩ poly (M.p :: t) = {M.q} := by
    ext x
    constructor
    · intro h; exact hB ▸ (⟨h.2,hfar h.1⟩ : x ∈ poly (M.p :: t) ∩ closedBall M.b M.s)
    · rintro rfl; exact ⟨left_mem_segment ℝ _ _,hQb⟩
  have hsnoc := IsArcList.snoc M.p t hL (by rw [ht]; exact hbq) (by rw [ht]; exact hMeet)
  have hext : poly (M.p :: (t++[M.b])) = poly (M.p :: t) ∪ segment ℝ M.q M.b := by
    rw [poly_snoc,ht]
  have hnearMeet : segment ℝ M.a M.p ∩ poly (M.p :: (t++[M.b])) = {M.p} := by
    rw [hext]
    ext x
    constructor
    · rintro ⟨hx,hx' | hx'⟩
      · exact hA ▸ (⟨hx',hnear hx⟩ : x ∈ poly (M.p :: t) ∩ closedBall M.a M.r)
      · exact (Set.disjoint_left.mp M.separate (hnear hx) (hfar hx')).elim
    · rintro rfl; exact ⟨right_mem_segment ℝ _ _,Or.inl hPb⟩
  have hfull : IsArcList (M.a :: M.p :: (t++[M.b])) := ⟨hap,hnearMeet,hsnoc⟩
  refine ⟨hfull,?_,?_⟩
  · simpa only [lastP_append] using isArcBetween_poly M.a M.p (t++[M.b]) hfull
  · rw [poly_cons_cons,hext]

/-- Transport a polygonal chain as a polygonal chain, also for a
reflection. The conclusion is an equality of its full segment support. -/
theorem moved_poly (g : Plane ≃ᵢ Plane) : ∀ l : List Plane,
    g '' poly l = poly (l.map g) := by
  intro l
  induction l with
  | nil => simp
  | cons x xs ih =>
    cases xs with
    | nil => simp
    | cons y ys =>
      rw [poly_cons_cons,image_union,ih]
      change g '' segment ℝ x y ∪ _ = segment ℝ (g x) (g y) ∪ _
      rw [show g '' segment ℝ x y = segment ℝ (g x) (g y) from
        image_segment ℝ g.toRealAffineIsometryEquiv.toAffineEquiv.toAffineMap x y]
      rfl

/-- `full` is assembled from a middle and its two radii. The geometric
hypotheses are that the moved middles are disjoint, that centers sharing
a placement have disjoint disks unless equal, and that every middle
visits any center disk only at its own ports. This is a direct set-level
embedding test, independent of planar orientation or path enumeration. -/
theorem assembled_edges_meet_only_at_vertices {E : Type*} (rel : E → E → Prop)
    (c p : E → Bool → Plane) (mid : E → Set Plane) {r : ℝ} (hr : 0 < r)
    (hport : ∀ e b, p e b ∈ mid e) (hsph : ∀ e b, dist (p e b) (c e b) = r)
    (hmid : ∀ e f, rel e f → Disjoint (mid e) (mid f))
    (hdisks : ∀ e f, rel e f → ∀ i j, c e i ≠ c f j →
      Disjoint (closedBall (c e i) r) (closedBall (c f j) r))
    (hvisit : ∀ e f, rel e f →
       (∀ i z, z ∈ mid f → z ∈ closedBall (c e i) r →
         ∃ j, c f j = c e i ∧ z = p f j) ∧
       (∀ j z, z ∈ mid e → z ∈ closedBall (c f j) r →
         ∃ i, c e i = c f j ∧ z = p e i)) :
    ∀ e f, rel e f → ∀ z,
      z ∈ mid e ∪ (⋃ i, segment ℝ (c e i) (p e i)) →
      z ∈ mid f ∪ (⋃ j, segment ℝ (c f j) (p f j)) →
      ∃ i j, z = c e i ∧ z = c f j := by
  intro e f hef z hE hF
  have radial (e : E) (i : Bool) :
      segment ℝ (c e i) (p e i) ⊆ closedBall (c e i) r :=
    round_segment_subset hr.le (hsph e i).le
  have hsep := Set.disjoint_left.mp (hmid e f hef)
  rcases hE with hm | he <;> rcases hF with hn | hf
  · exact (hsep hm hn).elim
  · obtain ⟨j,hj⟩ := mem_iUnion.mp hf
    obtain ⟨i,hij,hzp⟩ := (hvisit e f hef).2 j z hm (radial f j hj)
    have hdr : dist z (c f j) = r := by rw [← hij,hzp,hsph]
    have heq := radial_sphere_unique hr (hsph f j) hj hdr
    exact (hsep hm (heq ▸ hport f j)).elim
  · obtain ⟨i,hi⟩ := mem_iUnion.mp he
    obtain ⟨j,hij,hzp⟩ := (hvisit e f hef).1 i z hn (radial e i hi)
    have hdr : dist z (c e i) = r := by rw [← hij,hzp,hsph]
    have heq := radial_sphere_unique hr (hsph e i) hi hdr
    exact (hsep (heq ▸ hport e i) hn).elim
  · obtain ⟨i,hi⟩ := mem_iUnion.mp he
    obtain ⟨j,hj⟩ := mem_iUnion.mp hf
    by_cases h : c e i = c f j
    · have hne : p e i ≠ p f j := fun hEq => hsep (hport e i) (hEq ▸ hport f j)
      have hj' : z ∈ segment ℝ (c e i) (p f j) := h ▸ hj
      have hs' : dist (p f j) (c e i) = r := h ▸ hsph f j
      have hz := distinct_round_radii hr (hsph e i) hs' hne hi hj'
      exact ⟨i,j,hz,hz.trans h⟩
    · exact (Set.disjoint_left.mp (hdisks e f hef i j h) (radial e i hi) (radial f j hj)).elim

end CurvedJ3.PolyReplace

#print axioms CurvedJ3.PolyReplace.RoundMiddle.glue_radials
#print axioms CurvedJ3.PolyReplace.assembled_edges_meet_only_at_vertices
