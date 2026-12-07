import CurvedDudeney.Alpha.Incidence
import CurvedDudeney.Alpha.GermMatch
import CurvedDudeney.Eta.RoundTwoImpl

set_option autoImplicit false
noncomputable section
namespace CurvedDudeney.Alpha
open Set unitInterval
open scoped Classical

/-- Finite closed covers are locally carried by their sole owner.
No regularity of the sets or dimension assumption is needed. -/
theorem finite_closed_cover_local_owner {ι X : Type*} [Finite ι]
    [PseudoMetricSpace X] {P : ι → Set X} {K : Set X} {i : ι} {x : X}
    (hclosed : ∀ j, IsClosed (P j)) (hcover : (⋃ j, P j) = K)
    (hn : ∀ j, j ≠ i → x ∉ P j) :
    ∃ ρ : ℝ, 0 < ρ ∧ K ∩ Metric.ball x ρ ⊆ P i := by
  let U : Set X := ⋂ j : {j : ι // j ≠ i}, (P j.val)ᶜ
  have hU : IsOpen U := isOpen_iInter_of_finite fun j => (hclosed j.val).isOpen_compl
  have hxU : x ∈ U := mem_iInter.mpr fun j => hn j.val j.property
  obtain ⟨ρ,hρ,hball⟩ := Metric.isOpen_iff.mp hU x hxU
  refine ⟨ρ,hρ,?_⟩
  rintro y ⟨hy,hyb⟩
  obtain ⟨j,hj⟩ := mem_iUnion.mp (hcover.ge hy)
  by_cases he : j = i
  · simpa only [he] using hj
  · exact False.elim ((mem_iInter.mp (hball hyb) ⟨j,he⟩) hj)

/-- At a true nonjunction of the exterior, the entire nearby part of the
outer region, including its frontier, belongs to the same closed owner. -/
theorem exterior_sole_owner_near {D : Three} {c : Placement} {x : Plane}
    {i : Fin 3} (hx : x ∈ frontier (outerRegion c))
    (hi : i ∈ actualOwners D c x) (hn : ¬ ExteriorJunction D c x) :
    ∃ ρ : ℝ, 0 < ρ ∧
      outerRegion c ∩ Metric.ball x ρ ⊆ D.placed c i ∧
      frontier (outerRegion c) ∩ Metric.ball x ρ ⊆ frontier (D.placed c i) := by
  have hnot (j : Fin 3) (hji : j ≠ i) : x ∉ D.placed c j := by
    intro hj
    have hj' := (actualOwners_at_outer hx j).mpr hj
    have hc : 1 < (actualOwners D c x).card :=
      Finset.one_lt_card.mpr ⟨i,hi,j,hj',hji.symm⟩
    exact hn ⟨hx,by omega⟩
  obtain ⟨ρ,hρ,hsub⟩ := finite_closed_cover_local_owner
    (placedClosed D c) (placedCover D c) hnot
  refine ⟨ρ,hρ,hsub,?_⟩
  rintro y ⟨hy,hyb⟩
  have hyK := (outerClosed D c).closure_eq.le (frontier_subset_closure hy)
  rw [(placedClosed D c i).frontier_eq]
  exact ⟨hsub ⟨hyK,hyb⟩,fun h => hy.2 (interior_mono (placedSubset D c i) h)⟩

/-- Same-germ equality is independent of a choice of common radius. -/
theorem sameGermAt_trans {x : Plane} {a b d : Arc}
    (hab : SameGermAt x a b) (hbd : SameGermAt x b d) : SameGermAt x a d := by
  obtain ⟨ρ,hρ,h₁⟩ := hab
  obtain ⟨tau,htau,h₂⟩ := hbd
  refine ⟨min ρ tau,lt_min hρ htau,?_⟩
  have restrict_eq (u v : Arc) (R : ℝ)
      (h : u.carrier ∩ Metric.ball x R = v.carrier ∩ Metric.ball x R)
      (hle : min ρ tau ≤ R) :
      u.carrier ∩ Metric.ball x (min ρ tau) =
        v.carrier ∩ Metric.ball x (min ρ tau) := by
    apply subset_antisymm
    · rintro y ⟨hy,hyb⟩
      exact ⟨(h.le ⟨hy,Metric.ball_subset_ball hle hyb⟩).1,hyb⟩
    · rintro y ⟨hy,hyb⟩
      exact ⟨(h.ge ⟨hy,Metric.ball_subset_ball hle hyb⟩).1,hyb⟩
  exact (restrict_eq a b ρ h₁ (min_le_left _ _)).trans
    (restrict_eq b d tau h₂ (min_le_right _ _))

theorem sameGermAt_symm {x : Plane} {a b : Arc}
    (h : SameGermAt x a b) : SameGermAt x b a := by
  obtain ⟨ρ,hρ,he⟩ := h
  exact ⟨ρ,hρ,he.symm⟩

/-- One-sided straightness is a germ invariant, not a property of a
chosen parametrization or of the whole carrier. -/
theorem locallyStraightGerm_congr {x : Plane} {a b : Arc}
    (ha : a.start = x) (hb : b.start = x) (h : SameGermAt x a b) :
    LocallyStraightGerm a ↔ LocallyStraightGerm b := by
  constructor
  · rintro ⟨d,hd,he,hg⟩
    refine ⟨d,hd,he.trans (ha.trans hb.symm),?_⟩
    rw [ha] at hg
    rw [hb]
    exact sameGermAt_trans (sameGermAt_symm h) hg
  · rintro ⟨d,hd,he,hg⟩
    refine ⟨d,hd,he.trans (hb.trans ha.symm),?_⟩
    rw [hb] at hg
    rw [ha]
    exact sameGermAt_trans h hg

/-- A point of a supporting line of a planar set is not interior when
the supporting normal is nonzero. -/
theorem supporting_line_not_interior {K : Set Plane} {x : Plane}
    {a b t : ℝ} (hsub : K ⊆ Eta.lo a b t) (hn : a ≠ 0 ∨ b ≠ 0)
    (he : Eta.lin a b x = t) : x ∉ interior K := by
  intro hx
  let v := Eta.point a b
  have hv : 0 < Eta.lin a b v := by
    change 0 < Eta.lin a b (Eta.point a b)
    simp only [Eta.lin,Eta.point_zero,Eta.point_one]
    rcases hn with hn | hn
    · nlinarith [sq_pos_of_ne_zero hn,sq_nonneg b]
    · nlinarith [sq_nonneg a,sq_pos_of_ne_zero hn]
  let f : ℝ → Plane := fun s => x + s • v
  have hf : Continuous f := by unfold f; fun_prop
  have ho : IsOpen (f ⁻¹' interior K) := isOpen_interior.preimage hf
  have h0 : (0 : ℝ) ∈ f ⁻¹' interior K := by simpa [f] using hx
  obtain ⟨ε,hε,hball⟩ := Metric.isOpen_iff.mp ho 0 h0
  have hs : ε/2 ∈ Metric.ball (0 : ℝ) ε := by
    rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_pos (by positivity)]
    linarith
  have hh := hsub (interior_subset (hball hs))
  change Eta.lin a b (x + (ε/2) • v) ≤ t at hh
  have hc : Eta.lin a b (x + (ε/2) • v) =
      Eta.lin a b x + (ε/2) * Eta.lin a b v := by
    simp only [Eta.lin,PiLp.add_apply,PiLp.smul_apply,smul_eq_mul]
    ring
  rw [hc,he] at hh
  linarith [mul_pos (half_pos hε) hv]

/-- A compact segment in a supporting face is a boundary segment.
Convexity is used only for the outer polygon, never for the pieces. -/
theorem supporting_face_segment {K : Set Plane} {x y : Plane} {a b t : ℝ}
    (hK : Convex ℝ K) (hsub : K ⊆ Eta.lo a b t)
    (hn : a ≠ 0 ∨ b ≠ 0) (hx : x ∈ K) (hy : y ∈ K)
    (hex : Eta.lin a b x = t) (hey : Eta.lin a b y = t) :
    segment ℝ x y ⊆ frontier K := by
  intro z hz
  have hzK := hK.segment_subset hx hy hz
  have hez : Eta.lin a b z = t := by
    obtain ⟨u,v,_,_,huv,rfl⟩ := hz
    have hc : Eta.lin a b (u • x + v • y) =
        u * Eta.lin a b x + v * Eta.lin a b y := by
      simp only [Eta.lin,PiLp.add_apply,PiLp.smul_apply,smul_eq_mul]
      ring
    rw [hc,hex,hey,← add_mul,huv,one_mul]
  exact ⟨subset_closure hzK,supporting_line_not_interior hsub hn hez⟩

/-- A frontier point of a finite intersection of closed halfspaces has
an active constraint. Strict inequalities define an open neighborhood. -/
theorem frontier_active_halfspace {ι : Type*} [Finite ι]
    {K : Set Plane} (a b d : ι → ℝ)
    (hK : K = ⋂ j, Eta.lo (a j) (b j) (d j)) {x : Plane}
    (hx : x ∈ frontier K) : ∃ j, Eta.lin (a j) (b j) x = d j := by
  have hclosed : IsClosed K := by
    rw [hK]
    exact isClosed_iInter fun j => Eta.lo_closed (a j) (b j) (d j)
  have hxK := hclosed.closure_eq.le (frontier_subset_closure hx)
  have hle (j : ι) : Eta.lin (a j) (b j) x ≤ d j := by
    rw [hK] at hxK
    exact mem_iInter.mp hxK j
  by_contra hn
  have hlt (j : ι) : Eta.lin (a j) (b j) x < d j :=
    lt_of_le_of_ne (hle j) (fun he => hn ⟨j,he⟩)
  let U : Set Plane := ⋂ j, {z | Eta.lin (a j) (b j) z < d j}
  have hU : IsOpen U := isOpen_iInter_of_finite fun j =>
    isOpen_lt (Eta.lin_continuous (a j) (b j)) continuous_const
  have hxU : x ∈ U := mem_iInter.mpr hlt
  have hsub : U ⊆ K := by
    rw [hK]
    intro z hz
    exact mem_iInter.mpr fun j => (show Eta.lin (a j) (b j) z < d j from
      mem_iInter.mp hz j).le
  exact hx.2 (hU.subset_interior_iff.mpr hsub hxU)

/-- Any boundary point of a convex polygon whose actual supporting faces
are nondegenerate starts a nondegenerate straight boundary segment. -/
theorem frontier_segment_of_faces {ι : Type*} [Finite ι] {K : Set Plane}
    (a b d : ι → ℝ) (hK : K = ⋂ j, Eta.lo (a j) (b j) (d j))
    (hconv : Convex ℝ K) (hn : ∀ j, a j ≠ 0 ∨ b j ≠ 0)
    (hface : ∀ j, ∃ u v : Plane, u ≠ v ∧ u ∈ K ∧ v ∈ K ∧
      Eta.lin (a j) (b j) u = d j ∧ Eta.lin (a j) (b j) v = d j)
    {x : Plane} (hx : x ∈ frontier K) :
    ∃ y : Plane, x ≠ y ∧ segment ℝ x y ⊆ frontier K := by
  obtain ⟨j,hj⟩ := frontier_active_halfspace a b d hK hx
  obtain ⟨u,v,huv,hu,hv,hu',hv'⟩ := hface j
  have hclosed : IsClosed K := by
    rw [hK]
    exact isClosed_iInter fun k => Eta.lo_closed (a k) (b k) (d k)
  have hxK := hclosed.closure_eq.le (frontier_subset_closure hx)
  have hsub : K ⊆ Eta.lo (a j) (b j) (d j) := by
    rw [hK]
    intro z hz
    exact mem_iInter.mp hz j
  by_cases he : x = u
  · exact ⟨v,(fun h => huv (he.symm.trans h)),supporting_face_segment hconv hsub (hn j) hxK hv hj hv'⟩
  · exact ⟨u,he,supporting_face_segment hconv hsub (hn j) hxK hu hj hu'⟩

private theorem triangle_corner_injective : Function.Injective triangleCorner := by
  intro i j he
  by_contra hn
  have hd := triangleCorner_dist_sq hn
  rw [he,dist_self] at hd
  norm_num at hd

theorem triangle_frontier_segment {x : Plane} (hx : x ∈ frontier triangle) :
    ∃ y : Plane, x ≠ y ∧ segment ℝ x y ⊆ frontier triangle := by
  let a : Fin 3 → ℝ := ![0,-Real.sqrt 3,Real.sqrt 3]
  let b : Fin 3 → ℝ := ![-1,1,1]
  let d : Fin 3 → ℝ := ![0,0,2*Real.sqrt 3]
  have hK : triangle = ⋂ j, Eta.lo (a j) (b j) (d j) := by
    ext z
    rw [mem_iInter]
    change (0 ≤ z 1 ∧ z 1 ≤ Real.sqrt 3*z 0 ∧
      z 1 ≤ Real.sqrt 3*(2-z 0)) ↔ ∀ j, Eta.lin (a j) (b j) z ≤ d j
    constructor
    · intro hz j
      fin_cases j <;> simp [a,b,d,Eta.lin] <;> linarith [hz.1,hz.2.1,hz.2.2]
    · intro hz
      have h0 := hz 0
      have h1 := hz 1
      have h2 := hz 2
      simp [a,b,d,Eta.lin] at h0 h1 h2
      exact ⟨by linarith,by linarith,by linarith⟩
  have hn (j : Fin 3) : a j ≠ 0 ∨ b j ≠ 0 := by
    right
    fin_cases j <;> norm_num [b]
  have hne (i j : Fin 3) (h : i ≠ j) : triangleCorner i ≠ triangleCorner j :=
    fun he => h (triangle_corner_injective he)
  apply frontier_segment_of_faces a b d hK Eta.audited_triangle_convex hn ?_ hx
  intro j
  fin_cases j
  · refine ⟨triangleCorner 0,triangleCorner 1,hne 0 1 (by decide),
      triangleCorner_mem _,triangleCorner_mem _,?_,?_⟩ <;>
      norm_num [a,b,d,triangleCorner,Eta.lin]
  · refine ⟨triangleCorner 0,triangleCorner 2,hne 0 2 (by decide),
      triangleCorner_mem _,triangleCorner_mem _,?_,?_⟩
    · norm_num [a,b,d,triangleCorner,Eta.lin]
    · change -Real.sqrt 3 * 1 + 1 * Real.sqrt 3 = 0
      ring
  · refine ⟨triangleCorner 1,triangleCorner 2,hne 1 2 (by decide),
      triangleCorner_mem _,triangleCorner_mem _,?_,?_⟩
    · change Real.sqrt 3 * 2 + 1 * 0 = 2 * Real.sqrt 3
      ring
    · change Real.sqrt 3 * 1 + 1 * Real.sqrt 3 = 2 * Real.sqrt 3
      ring

/-- The same supporting-face argument applies to any positive square. -/
theorem square_frontier_segment {s : ℝ} (hs : 0 < s) {x : Plane}
    (hx : x ∈ frontier (square s)) :
    ∃ y : Plane, x ≠ y ∧ segment ℝ x y ⊆ frontier (square s) := by
  let a : Fin 4 → ℝ := ![-1,1,0,0]
  let b : Fin 4 → ℝ := ![0,0,-1,1]
  let d : Fin 4 → ℝ := ![0,s,0,s]
  have hK : square s = ⋂ j, Eta.lo (a j) (b j) (d j) := by
    ext z
    rw [mem_iInter]
    change (0 ≤ z 0 ∧ z 0 ≤ s ∧ 0 ≤ z 1 ∧ z 1 ≤ s) ↔
      ∀ j, Eta.lin (a j) (b j) z ≤ d j
    constructor
    · intro hz j
      fin_cases j <;> simp [a,b,d,Eta.lin] <;>
        linarith [hz.1,hz.2.1,hz.2.2.1,hz.2.2.2]
    · intro hz
      have h0 := hz 0
      have h1 := hz 1
      have h2 := hz 2
      have h3 := hz 3
      simp [a,b,d,Eta.lin] at h0 h1 h2 h3
      exact ⟨by linarith,by linarith,by linarith,by linarith⟩
  have hn (j : Fin 4) : a j ≠ 0 ∨ b j ≠ 0 := by
    fin_cases j <;> norm_num [a,b]
  have hm (u v : ℝ) (hu : 0 ≤ u ∧ u ≤ s) (hv : 0 ≤ v ∧ v ≤ s) :
      Eta.point u v ∈ square s := by
    simpa only [square,mem_setOf_eq,Eta.point_zero,Eta.point_one] using
      And.intro hu.1 (And.intro hu.2 hv)
  have h0 : 0 ≤ (0 : ℝ) ∧ 0 ≤ s := ⟨le_rfl,hs.le⟩
  have h1 : 0 ≤ s ∧ s ≤ s := ⟨hs.le,le_rfl⟩
  have hne0 (u : ℝ) : Eta.point u 0 ≠ Eta.point u s := by
    intro h
    have he := congrArg (fun p : Plane => p 1) h
    simp only [Eta.point_one] at he
    linarith
  have hne1 (v : ℝ) : Eta.point 0 v ≠ Eta.point s v := by
    intro h
    have he := congrArg (fun p : Plane => p 0) h
    simp only [Eta.point_zero] at he
    linarith
  apply frontier_segment_of_faces a b d hK (Eta.audited_square_convex s) hn ?_ hx
  intro j
  fin_cases j
  · exact ⟨Eta.point 0 0,Eta.point 0 s,hne0 0,hm _ _ h0 h0,hm _ _ h0 h1,
      by simp [a,b,d,Eta.lin],by simp [a,b,d,Eta.lin]⟩
  · exact ⟨Eta.point s 0,Eta.point s s,hne0 s,hm _ _ h1 h0,hm _ _ h1 h1,
      by simp [a,b,d,Eta.lin],by simp [a,b,d,Eta.lin]⟩
  · exact ⟨Eta.point 0 0,Eta.point s 0,hne1 0,hm _ _ h0 h0,hm _ _ h1 h0,
      by simp [a,b,d,Eta.lin],by simp [a,b,d,Eta.lin]⟩
  · exact ⟨Eta.point 0 s,Eta.point s s,hne1 s,hm _ _ h0 h1,hm _ _ h1 h1,
      by simp [a,b,d,Eta.lin],by simp [a,b,d,Eta.lin]⟩

/-- Shrink an actual segment at its start into any prescribed ball. -/
theorem small_frontier_segment {K : Set Plane} {x y : Plane} {ρ : ℝ}
    (hxy : x ≠ y) (hsub : segment ℝ x y ⊆ K) (hρ : 0 < ρ) :
    ∃ z : Plane, x ≠ z ∧ segment ℝ x z ⊆ K ∩ Metric.ball x ρ := by
  let f : ℝ → Plane := fun t => x + t • (y-x)
  have hf : Continuous f := by unfold f; fun_prop
  have ho : IsOpen (f ⁻¹' Metric.ball x ρ) := Metric.isOpen_ball.preimage hf
  have h0 : (0 : ℝ) ∈ f ⁻¹' Metric.ball x ρ := by
    simpa [f,Metric.mem_ball] using hρ
  obtain ⟨ε,hε,hball⟩ := Metric.isOpen_iff.mp ho 0 h0
  let t := min (ε/2) 1
  have ht : 0 < t := lt_min (half_pos hε) zero_lt_one
  have ht1 : t ≤ 1 := min_le_right _ _
  have htε : t < ε := (min_le_left _ _).trans_lt (half_lt_self hε)
  have htb : t ∈ Metric.ball (0 : ℝ) ε := by
    rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_pos ht]
    exact htε
  have hz : f t ∈ segment ℝ x y := by
    rw [segment_eq_image']
    exact ⟨t,⟨ht.le,ht1⟩,rfl⟩
  have hne : x ≠ f t := by
    intro he
    have hh : t • (y-x) = 0 := by
      change x = x + t • (y-x) at he
      exact (add_left_cancel (he.symm.trans (add_zero x).symm))
    rcases smul_eq_zero.mp hh with h | h
    · exact (ne_of_gt ht) h
    · exact hxy (sub_eq_zero.mp h).symm
  refine ⟨f t,hne,?_⟩
  intro z hz'
  exact ⟨hsub ((convex_segment (𝕜 := ℝ) x y).segment_subset (left_mem_segment ℝ x y) hz hz'),
    (convex_ball x ρ).segment_subset (Metric.mem_ball_self hρ) (hball htb) hz'⟩

/-- The parametrization of a nondegenerate segment is a compact arc. -/
def straightSegmentArc (x y : Plane) (hxy : x ≠ y) : Arc where
  point := fun t => x + (t : ℝ) • (y-x)
  continuous := by fun_prop
  injective := by
    intro s t he
    have h := add_left_cancel he
    have hz : ((s : ℝ)-(t : ℝ)) • (y-x) = 0 := by
      rw [sub_smul,h,sub_self]
    rcases smul_eq_zero.mp hz with h0 | h0
    · exact Subtype.ext (sub_eq_zero.mp h0)
    · exact False.elim (hxy (sub_eq_zero.mp h0).symm)

theorem straightSegmentArc_carrier (x y : Plane) (hxy : x ≠ y) :
    (straightSegmentArc x y hxy).carrier = segment ℝ x y := by
  rw [segment_eq_image']
  ext z
  exact ⟨fun ⟨t,he⟩ => ⟨t,t.property,he⟩,
    fun ⟨t,ht,he⟩ => ⟨⟨t,ht⟩,he⟩⟩

theorem straightSegmentArc_straight (x y : Plane) (hxy : x ≠ y) :
    (straightSegmentArc x y hxy).IsStraight := by
  have h₀ : (straightSegmentArc x y hxy).start = x := by
    change x + (0 : ℝ) • (y-x) = x
    simp
  have h₁ : (straightSegmentArc x y hxy).finish = y := by
    change x + (1 : ℝ) • (y-x) = y
    simp only [one_smul]
    abel
  unfold Arc.IsStraight
  rw [h₀,h₁,straightSegmentArc_carrier]

/-- A segment in the actual placed boundary gives an intrinsic arc.
The target case pulls back the entire segment by the actual isometry. -/
theorem exteriorStraight_of_physical_segment {D : Three} (c : Placement)
    (p : IntrinsicPoint D) {y : Plane} (hne : physical c p ≠ y)
    (hB : segment ℝ (physical c p) y ⊆ frontier (D.placed c p.owner))
    (hO : segment ℝ (physical c p) y ⊆ frontier (outerRegion c)) :
    Beta.ExteriorStraight c p := by
  cases c
  · let a := straightSegmentArc p.point y hne
    have hc : a.carrier = segment ℝ p.point y := straightSegmentArc_carrier p.point y hne
    have hb : a.carrier ⊆ frontier (D.pieces p.owner) := by
      rw [hc]
      exact hB
    refine ⟨⟨p.owner,a,hb⟩,rfl,straightSegmentArc_straight p.point y hne,?_,?_⟩
    · change p.point ∈ a.carrier
      rw [hc]
      exact left_mem_segment ℝ _ _
    · change a.carrier ⊆ frontier (outerRegion .source)
      rw [hc]
      exact hO
  · let g := D.motion p.owner
    let z := g.symm y
    have hgz : g z = y := g.apply_symm_apply y
    have hn : p.point ≠ z := by
      intro he
      exact hne ((congrArg g he).trans hgz)
    let a := straightSegmentArc p.point z hn
    have hc : a.carrier = segment ℝ p.point z := straightSegmentArc_carrier p.point z hn
    have hmap : g '' a.carrier = segment ℝ (g p.point) y := by
      rw [hc]
      have he := image_segment ℝ g.toRealAffineIsometryEquiv.toAffineEquiv.toAffineMap p.point z
      change g '' segment ℝ p.point z = segment ℝ (g p.point) (g z) at he
      rw [hgz] at he
      exact he
    have hb : a.carrier ⊆ frontier (D.pieces p.owner) := by
      intro w hw
      have h := hB (hmap.le (mem_image_of_mem g hw))
      change g.toHomeomorph w ∈ frontier (g.toHomeomorph '' D.pieces p.owner) at h
      rw [← g.toHomeomorph.image_frontier] at h
      obtain ⟨v,hv,he⟩ := h
      exact (g.injective he) ▸ hv
    refine ⟨⟨p.owner,a,hb⟩,rfl,straightSegmentArc_straight p.point z hn,?_,?_⟩
    · change p.point ∈ a.carrier
      rw [hc]
      exact left_mem_segment ℝ _ _
    · change g '' a.carrier ⊆ frontier (outerRegion .target)
      rw [hmap]
      exact hO

/-- A sole exterior owner has a genuine nondegenerate exterior segment.
No such assertion is made for a middle owner at a marked junction. -/
theorem exteriorStraight_of_nonjunction {D : Three} (c : Placement)
    (p : IntrinsicPoint D) (hx : physical c p ∈ frontier (outerRegion c))
    (hn : ¬ ExteriorJunction D c (physical c p)) : Beta.ExteriorStraight c p := by
  obtain ⟨ρ,hρ,_,hnear⟩ := exterior_sole_owner_near hx (actualBoundary c p) hn
  have hseg : ∃ y : Plane, physical c p ≠ y ∧
      segment ℝ (physical c p) y ⊆ frontier (outerRegion c) := by
    cases c
    · exact triangle_frontier_segment hx
    · exact square_frontier_segment (Real.sqrt_pos.2 (Real.sqrt_pos.2 (by norm_num))) hx
  obtain ⟨y,hy,hsub⟩ := hseg
  obtain ⟨z,hz,hsmall⟩ := small_frontier_segment hy hsub hρ
  exact exteriorStraight_of_physical_segment c p hz (hsmall.trans hnear)
    (hsmall.trans inter_subset_left)

theorem unmarkedExteriorStraight {D : Three} {inc : Incidence D}
    (J : IncidenceGeometry inc) : UnmarkedExteriorStraight inc := by
  intro c p hm hx
  apply exteriorStraight_of_nonjunction c p hx
  intro hj
  exact hm ((J.markExact c p).mpr (Or.inr (Or.inl hj)))

theorem ownerExteriorStraight (D : Three) : OwnerExteriorStraight D := by
  intro i
  obtain ⟨o,ho⟩ := triangleCorners_unique D
  obtain ⟨j,hj⟩ := o.surjective i
  have hx := triangleCorner_frontier D j
  have hi : i ∈ actualOwners D .source (triangleCorner j) :=
    (actualOwners_at_outer hx i).mpr ((ho j i).mpr hj.symm)
  obtain ⟨p,hp,he⟩ := allPlacedBoundary .source (triangleCorner j) i hi
  refine ⟨p,hp,exteriorStraight_of_nonjunction .source p ?_ ?_⟩
  · rw [he]
    exact hx
  · rw [he]
    exact triangleCorner_not_junction D j

theorem exteriorIntervals : ExteriorIntervalSupply := by
  intro D inc J
  exact ⟨unmarkedExteriorStraight J,ownerExteriorStraight D⟩


/-- A germ contains a non-start point in every positive-radius neighborhood. -/
theorem germ_nonstart_in_ball (a : Arc) {x : Plane} (ha : a.start = x)
    {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ y ∈ a.carrier, y ∈ Metric.ball x ρ ∧ y ≠ x := by
  obtain ⟨t,ht,hsmall⟩ := arcPrefix_small a hρ
  refine ⟨a.point t,⟨t,rfl⟩,?_,?_⟩
  · rw [← ha]
    exact hsmall ⟨t,⟨unitInterval.nonneg',le_rfl⟩,rfl⟩
  · intro he
    exact (ne_of_gt ht) (a.injective (he.trans ha.symm))

/-- The two flags of a Jordan boundary at a site are distinct as germs.
This needs no choice of positive traversal. -/
theorem boundaryGerms_distinct {D : Three} {c : Placement} {x : Plane}
    {i : Fin 3} (G : BoundaryGerms D c x i) :
    ¬ SameGermAt x G.incoming G.outgoing := by
  rintro ⟨ρ,hρ,he⟩
  obtain ⟨y,hy,hyb,hne⟩ := germ_nonstart_in_ball G.incoming G.incomingStart hρ
  exact hne (G.meet.le ⟨hy,(he.le ⟨hy,hyb⟩).1⟩)

theorem sameGerm_unique_flag {D : Three} {c : Placement} {x : Plane}
    {i : Fin 3} (G : BoundaryGerms D c x i) {a : Arc}
    (h : SameGermAt x a G.incoming) : ¬ SameGermAt x a G.outgoing :=
  fun h' => boundaryGerms_distinct G (sameGermAt_trans (sameGermAt_symm h) h')

/-- A punctured local branch cannot be shared by three distinct owners:
true triple contacts are isolated. -/
theorem local_germ_at_most_two_owners {D : Three} {c : Placement} {x : Plane}
    (T : TwoCuts (outerRegion c) (D.placed c)) (a : Arc) (ha : a.start = x)
    {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    {ρ : ℝ} (hρ : 0 < ρ)
    (hi : a.carrier ∩ Metric.ball x ρ ⊆ frontier (D.placed c i))
    (hj : a.carrier ∩ Metric.ball x ρ ⊆ frontier (D.placed c j))
    (hk : a.carrier ∩ Metric.ball x ρ ⊆ frontier (D.placed c k)) : False := by
  obtain ⟨δ,hδ,hiso⟩ := actualMarks_isolated T x
  obtain ⟨y,hy,hyb,hne⟩ := germ_nonstart_in_ball a ha (lt_min hρ hδ)
  have hmem : y ∈ a.carrier ∩ Metric.ball x ρ :=
    ⟨hy,Metric.ball_subset_ball (min_le_left _ _) hyb⟩
  exact hiso y (Metric.ball_subset_ball (min_le_right _ _) hyb) hne
    (actualMark_of_three_owners
      (three_owners_card ((mem_actualOwners D c y i).mpr (hi hmem))
        ((mem_actualOwners D c y j).mpr (hj hmem))
        ((mem_actualOwners D c y k).mpr (hk hmem)) hij hik hjk))

/-- An actual exterior germ can belong to only one owner locally.
This excludes the middle owner of an exterior triple from either exterior flag. -/
theorem outer_germ_unique_owner {D : Three} {c : Placement} {x : Plane}
    (T : TwoCuts (outerRegion c) (D.placed c)) (a : Arc) (ha : a.start = x)
    {i j : Fin 3} (hij : i ≠ j) {ρ : ℝ} (hρ : 0 < ρ)
    (ho : a.carrier ∩ Metric.ball x ρ ⊆ frontier (outerRegion c))
    (hi : a.carrier ∩ Metric.ball x ρ ⊆ frontier (D.placed c i))
    (hj : a.carrier ∩ Metric.ball x ρ ⊆ frontier (D.placed c j)) : False := by
  obtain ⟨δ,hδ,hiso⟩ := actualMarks_isolated T x
  obtain ⟨y,hy,hyb,hne⟩ := germ_nonstart_in_ball a ha (lt_min hρ hδ)
  have hmem : y ∈ a.carrier ∩ Metric.ball x ρ :=
    ⟨hy,Metric.ball_subset_ball (min_le_left _ _) hyb⟩
  have hc : 1 < (actualOwners D c y).card := Finset.one_lt_card.mpr
    ⟨i,(mem_actualOwners D c y i).mpr (hi hmem),
      j,(mem_actualOwners D c y j).mpr (hj hmem),hij⟩
  exact hiso y (Metric.ball_subset_ball (min_le_right _ _) hyb) hne
    (Or.inr (Or.inl ⟨ho hmem,hc⟩))


/-! ### Local link: actual truncated carriers, not all circle intersections -/

/-- The entire first-exit prefix is contained in the closed ball. -/
theorem firstExit_prefix_dist_le {a : Arc} {r : ℝ} (E : FirstExit a r)
    {y : Plane} (hy : y ∈ arcPrefix a E.parameter) : dist y a.start ≤ r := by
  obtain ⟨t,ht,rfl⟩ := hy
  rcases lt_or_eq_of_le ht.2 with h | h
  · exact (E.earlier t h).le
  · rw [h,E.distance]

/-- Only the first-exit endpoint of the prefix is on the exit circle.
Later parts of the original arc may return arbitrarily often. -/
theorem firstExit_prefix_sphere_unique {a : Arc} {r : ℝ} (E : FirstExit a r)
    {y : Plane} (hy : y ∈ arcPrefix a E.parameter) (hd : dist y a.start = r) :
    y = E.point := by
  obtain ⟨t,ht,rfl⟩ := hy
  rcases lt_or_eq_of_le ht.2 with h | h
  · exact (ne_of_lt (E.earlier t h) hd).elim
  · exact congrArg a.point h

/-- Equality of first-exit carriers, rather than merely of exit points.
This uses interval preconnectedness, not monotonicity of distance. -/
theorem firstExit_prefix_eq {a b : Arc} {x : Plane} {r ρ : ℝ}
    (ha : a.start = x) (hb : b.start = x)
    (h : a.carrier ∩ Metric.ball x ρ = b.carrier ∩ Metric.ball x ρ)
    (hr : r < ρ) (E : FirstExit a r) (F : FirstExit b r) :
    arcPrefix a E.parameter = arcPrefix b F.parameter := by
  have he := firstExit_sameGerm ha hb h hr E F
  have prefix_sub (u v : Arc) (hu : u.start = x) (hv : v.start = x)
      (H : u.carrier ∩ Metric.ball x ρ = v.carrier ∩ Metric.ball x ρ)
      (U : FirstExit u r) (V : FirstExit v r) (hUV : U.point = V.point) :
      arcPrefix v V.parameter ⊆ arcPrefix u U.parameter := by
    let A := arcPrefix u U.parameter
    have hsub : A ⊆ v.carrier := by
      intro y hy
      have hd := firstExit_prefix_dist_le U hy
      rw [hu] at hd
      exact (H.le ⟨image_subset_range _ _ hy,Metric.mem_ball.mpr (hd.trans_lt hr)⟩).1
    have hc := (arcPrefix_preconnected u U.parameter).preimage_of_isClosedMap
      v.injective v.continuous.isClosedMap hsub
    have h0 : (0 : ↥I) ∈ v.point ⁻¹' A := by
      change v.start ∈ A
      rw [hv,← hu]
      exact ⟨0,⟨le_rfl,unitInterval.nonneg'⟩,rfl⟩
    have hV : V.parameter ∈ v.point ⁻¹' A := by
      change V.point ∈ A
      rw [← hUV]
      exact ⟨U.parameter,⟨unitInterval.nonneg',le_rfl⟩,rfl⟩
    rintro y ⟨t,ht,rfl⟩
    exact hc.Icc_subset h0 hV ht
  exact subset_antisymm (prefix_sub b a hb ha h.symm F E he.symm)
    (prefix_sub a b ha hb h E F he)

/-- Distinct branches of the embedded local graph meet only at the
vertex on a sufficiently small neighborhood. -/
def GermDisjointAt (x : Plane) (a b : Arc) : Prop :=
  ∃ δ : ℝ, 0 < δ ∧ ∀ y ∈ Metric.ball x δ,
    y ∈ a.carrier → y ∈ b.carrier → y = x

theorem germDisjointAt_symm {x : Plane} {a b : Arc} (h : GermDisjointAt x a b) :
    GermDisjointAt x b a := by
  obtain ⟨δ,hδ,h⟩ := h
  exact ⟨δ,hδ,fun y hy hb ha => h y hy ha hb⟩

theorem germDisjointAt_congr {x : Plane} {a b u v : Arc}
    (ha : SameGermAt x a u) (hb : SameGermAt x b v) (h : GermDisjointAt x u v) :
    GermDisjointAt x a b := by
  obtain ⟨ρ,hρ,ha⟩ := ha
  obtain ⟨tau,htau,hb⟩ := hb
  obtain ⟨δ,hδ,h⟩ := h
  refine ⟨min ρ (min tau δ),lt_min hρ (lt_min htau hδ),?_⟩
  intro y hy hya hyb
  have hyρ := Metric.ball_subset_ball (min_le_left ρ (min tau δ)) hy
  have hym := Metric.ball_subset_ball (min_le_right ρ (min tau δ)) hy
  have hyt := Metric.ball_subset_ball (min_le_left tau δ) hym
  exact h y (Metric.ball_subset_ball (min_le_right tau δ) hym)
    (ha.le ⟨hya,hyρ⟩).1 (hb.le ⟨hyb,hyt⟩).1

/-- Both arcs lie locally in one Jordan boundary. Its two flags give
the only two possibilities, without a smoothness assumption. -/
theorem germs_on_one_boundary {D : Three} {c : Placement} {x : Plane} {i : Fin 3}
    (G : BoundaryGerms D c x i) {a b : Arc} (ha : a.start = x) (hb : b.start = x)
    (hA : ∃ δ : ℝ, 0 < δ ∧ a.carrier ∩ Metric.ball x δ ⊆ frontier (D.placed c i))
    (hB : ∃ δ : ℝ, 0 < δ ∧ b.carrier ∩ Metric.ball x δ ⊆ frontier (D.placed c i)) :
    SameGermAt x a b ∨ GermDisjointAt x a b := by
  have hd : GermDisjointAt x G.incoming G.outgoing :=
    ⟨1,by norm_num,fun y _ hy hz => G.meet.le ⟨hy,hz⟩⟩
  rcases sameGerm_of_local_boundary G a ha hA with h | h <;>
    rcases sameGerm_of_local_boundary G b hb hB with k | k
  · exact Or.inl (sameGermAt_trans h (sameGermAt_symm k))
  · exact Or.inr (germDisjointAt_congr h k hd)
  · exact Or.inr (germDisjointAt_congr h k (germDisjointAt_symm hd))
  · exact Or.inl (sameGermAt_trans h (sameGermAt_symm k))

/-- The true two-cut subdivision makes the collection of actual owner
germs an embedded star: any pair is locally equal or locally disjoint.
The argument uses isolation of actual marks and the fixed neighbor of
a germ, not the finiteness of its intersections with a circle. -/
theorem actualGerms_equal_or_disjoint {D : Three} {c : Placement} {x : Plane}
    (T : TwoCuts (outerRegion c) (D.placed c)) {i j : Fin 3} {a b : Arc}
    (ha : a.start = x) (hb : b.start = x)
    (hA : a.carrier ⊆ frontier (D.placed c i))
    (hB : b.carrier ⊆ frontier (D.placed c j)) :
    SameGermAt x a b ∨ GermDisjointAt x a b := by
  have hj : j ∈ actualOwners D c x :=
    (mem_actualOwners D c x j).mpr (by rw [← hb]; exact hB (arc_start_mem b))
  obtain ⟨G⟩ := boundaryGerms_exists hj
  have hlocalB : ∃ δ : ℝ, 0 < δ ∧ b.carrier ∩ Metric.ball x δ ⊆ frontier (D.placed c j) :=
    ⟨1,by norm_num,inter_subset_left.trans hB⟩
  by_cases hij : i = j
  · subst i
    exact germs_on_one_boundary G ha hb ⟨1,by norm_num,inter_subset_left.trans hA⟩ hlocalB
  obtain ⟨δ,hδ,hiso⟩ := actualMarks_isolated T x
  rcases actualGerm_neighbor T a ha hA with ⟨ρ,hρ,ho⟩ | ⟨k,hki,_,ρ,hρ,hk⟩
  · right
    refine ⟨min δ ρ,lt_min hδ hρ,?_⟩
    intro y hy hya hyb
    by_contra hn
    have hyi := (mem_actualOwners D c y i).mpr (hA hya)
    have hyj := (mem_actualOwners D c y j).mpr (hB hyb)
    have hcard := Finset.one_lt_card.mpr ⟨i,hyi,j,hyj,hij⟩
    exact hiso y (Metric.ball_subset_ball (min_le_left _ _) hy) hn
      (Or.inr (Or.inl ⟨ho ⟨hya,Metric.ball_subset_ball (min_le_right _ _) hy⟩,hcard⟩))
  · by_cases hkj : k = j
    · subst k
      exact germs_on_one_boundary G ha hb ⟨ρ,hρ,hk⟩ hlocalB
    · right
      refine ⟨min δ ρ,lt_min hδ hρ,?_⟩
      intro y hy hya hyb
      by_contra hn
      exact hiso y (Metric.ball_subset_ball (min_le_left _ _) hy) hn
        (actualMark_of_three_owners (three_owners_card
          ((mem_actualOwners D c y i).mpr (hA hya))
          ((mem_actualOwners D c y j).mpr (hB hyb))
          ((mem_actualOwners D c y k).mpr (hk ⟨hya,Metric.ball_subset_ball (min_le_right _ _) hy⟩))
          hij hki.symm (fun he => hkj he.symm)))

/-- For separated germs, their actual truncated first exits are disjoint
except for the vertex. They need not exhaust their untruncated arcs in the disk. -/
theorem firstExit_prefix_meet {a b : Arc} {x : Plane} {r δ : ℝ}
    (ha : a.start = x) (hb : b.start = x) (hr : r < δ)
    (h : ∀ y ∈ Metric.ball x δ, y ∈ a.carrier → y ∈ b.carrier → y = x)
    (E : FirstExit a r) (F : FirstExit b r) :
    arcPrefix a E.parameter ∩ arcPrefix b F.parameter = {x} := by
  apply subset_antisymm
  · rintro y ⟨hya,hyb⟩
    have hd := firstExit_prefix_dist_le E hya
    rw [ha] at hd
    exact h y (Metric.mem_ball.mpr (hd.trans_lt hr))
      (image_subset_range _ _ hya) (image_subset_range _ _ hyb)
  · intro y hy
    have he : y = x := hy
    subst y
    exact ⟨⟨0,⟨le_rfl,unitInterval.nonneg'⟩,ha⟩,
      ⟨0,⟨le_rfl,unitInterval.nonneg'⟩,hb⟩⟩

/-- The real interior/exterior label is constant on a connected subset
of the complement of the actual boundary. This is a topological side
test, not a test using chord directions. -/
theorem connected_boundary_side {K U : Set Plane} (hK : IsClosed K)
    (hU : IsPreconnected U) (havoid : ∀ y ∈ U, y ∉ frontier K) :
    U ⊆ interior K ∨ U ⊆ Kᶜ := by
  classical
  by_contra hn
  obtain ⟨y,hy,hyi⟩ := not_subset.mp (show ¬ U ⊆ interior K from fun h => hn (Or.inl h))
  obtain ⟨z,hz,hzc⟩ := not_subset.mp (show ¬ U ⊆ Kᶜ from fun h => hn (Or.inr h))
  have hzK : z ∈ K := by simpa only [mem_compl_iff,not_not] using hzc
  have hcover : U ⊆ K ∪ (interior K)ᶜ := by
    intro p hp
    by_cases hi : p ∈ interior K
    · exact Or.inl (interior_subset hi)
    · exact Or.inr hi
  obtain ⟨p,hp,hpK,hpI⟩ := isPreconnected_closed_iff.mp hU
    K (interior K)ᶜ hK isOpen_interior.isClosed_compl hcover
    ⟨z,hz,hzK⟩ ⟨y,hy,hyi⟩
  exact havoid p hp (by rw [hK.frontier_eq]; exact ⟨hpK,hpI⟩)

/-- In any local two-side chart of a regular closed region, the sides
have opposite actual labels. The chart may be nonlinear. Neither
side is defined by an angle or a chord. -/
theorem local_two_sides {K U V : Set Plane} {x : Plane} {δ : ℝ}
    (hK : IsClosed K) (hregular : closure (interior K) = K)
    (hx : x ∈ frontier K) (hδ : 0 < δ)
    (hU : IsPreconnected U) (hV : IsPreconnected V)
    (hu : ∀ y ∈ U, y ∉ frontier K) (hv : ∀ y ∈ V, y ∉ frontier K)
    (hcover : Metric.ball x δ \ frontier K ⊆ U ∪ V) :
    (U ⊆ interior K ∧ V ⊆ Kᶜ) ∨ (V ⊆ interior K ∧ U ⊆ Kᶜ) := by
  classical
  have hxin : x ∈ closure (interior K) := by
    rw [hregular]
    exact hK.closure_eq.le (frontier_subset_closure hx)
  have hxout : x ∈ closure Kᶜ := by
    rw [closure_compl]
    exact hx.2
  obtain ⟨p,hp,hpd⟩ := Metric.mem_closure_iff.mp hxin δ hδ
  obtain ⟨q,hq,hqd⟩ := Metric.mem_closure_iff.mp hxout δ hδ
  have hpUV := hcover ⟨Metric.mem_ball.mpr (by rwa [dist_comm]),fun h => h.2 hp⟩
  have hqUV := hcover ⟨Metric.mem_ball.mpr (by rwa [dist_comm]),fun h =>
    hq (hK.closure_eq.le (frontier_subset_closure h))⟩
  rcases connected_boundary_side hK hU hu with hUi | hUo
  · left
    refine ⟨hUi,?_⟩
    rcases connected_boundary_side hK hV hv with hVi | hVo
    · exact (hq (interior_subset (hqUV.elim (fun h => hUi h) (fun h => hVi h)))).elim
    · exact hVo
  · right
    refine ⟨?_,hUo⟩
    rcases connected_boundary_side hK hV hv with hVi | hVo
    · exact hVi
    · exact ((hpUV.elim (fun h => hUo h) (fun h => hVo h)) (interior_subset hp)).elim



/-- A common positive radius for a nonempty finite family of local
requirements. No particular finite graph is enumerated. -/
theorem finite_common_radius {ι : Type*} [Fintype ι] [Nonempty ι]
    (R : ι → ℝ) (hR : ∀ i, 0 < R i) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ i, δ ≤ R i := by
  classical
  obtain ⟨i,_,hi⟩ := Finset.exists_min_image Finset.univ R Finset.univ_nonempty
  exact ⟨R i,hR i,fun j => hi j (Finset.mem_univ j)⟩

/-- Synchronized embedded star of any finite collection of actual
boundary arcs: all equal germs have identical truncated carriers and
all distinct germs intersect exactly in the vertex. In particular,
the exit points are an injective index for the distinct branches. -/
theorem finite_actual_prefix_star {ι : Type*} [Fintype ι] [Nonempty ι]
    {D : Three} {c : Placement} {x : Plane}
    (T : TwoCuts (outerRegion c) (D.placed c))
    (owner : ι → Fin 3) (a : ι → Arc)
    (ha : ∀ i, (a i).start = x)
    (hB : ∀ i, (a i).carrier ⊆ frontier (D.placed c (owner i))) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ r : ℝ, 0 < r → r < δ →
      ∃ E : (i : ι) → FirstExit (a i) r,
        (∀ i j, SameGermAt x (a i) (a j) ↔ (E i).point = (E j).point) ∧
        (∀ i j, SameGermAt x (a i) (a j) →
          arcPrefix (a i) (E i).parameter = arcPrefix (a j) (E j).parameter) ∧
        (∀ i j, ¬ SameGermAt x (a i) (a j) →
          arcPrefix (a i) (E i).parameter ∩ arcPrefix (a j) (E j).parameter = {x}) := by
  classical
  have hp (ij : ι × ι) : ∃ R : ℝ, 0 < R ∧
      ((a ij.1).carrier ∩ Metric.ball x R = (a ij.2).carrier ∩ Metric.ball x R ∨
        (∀ y ∈ Metric.ball x R, y ∈ (a ij.1).carrier → y ∈ (a ij.2).carrier → y = x)) := by
    rcases actualGerms_equal_or_disjoint T (ha ij.1) (ha ij.2) (hB ij.1) (hB ij.2) with
      ⟨R,hR,h⟩ | ⟨R,hR,h⟩
    · exact ⟨R,hR,Or.inl h⟩
    · exact ⟨R,hR,Or.inr h⟩
  choose R hR hsep using hp
  obtain ⟨δ,hδ,hmin⟩ := finite_common_radius R hR
  obtain ⟨ε,hε,hemin⟩ := finite_common_radius
    (fun i => dist (a i).finish (a i).start)
    (fun i => dist_pos.mpr (arc_start_ne_finish (a i)).symm)
  refine ⟨min δ ε,lt_min hδ hε,?_⟩
  intro r hr hsmall
  let E (i : ι) : FirstExit (a i) r := Classical.choice
    (firstExit_exists (a i) hr (hsmall.le.trans ((min_le_right _ _).trans (hemin i))))
  have hrad (i j : ι) : r < R (i,j) :=
    hsmall.trans_le ((min_le_left _ _).trans (hmin (i,j)))
  have hdis (i j : ι)
      (h : ∀ y ∈ Metric.ball x (R (i,j)), y ∈ (a i).carrier →
        y ∈ (a j).carrier → y = x) :
      ¬ SameGermAt x (a i) (a j) := by
    rintro ⟨tau,htau,he⟩
    obtain ⟨y,hy,hyb,hne⟩ := germ_nonstart_in_ball (a i) (ha i)
      (lt_min (hR (i,j)) htau)
    exact hne (h y (Metric.ball_subset_ball (min_le_left _ _) hyb) hy
      (he.le ⟨hy,Metric.ball_subset_ball (min_le_right _ _) hyb⟩).1)
  have hneq (i j : ι)
      (h : ∀ y ∈ Metric.ball x (R (i,j)), y ∈ (a i).carrier →
        y ∈ (a j).carrier → y = x) : (E i).point ≠ (E j).point := by
    intro he
    have hmeet := firstExit_prefix_meet (ha i) (ha j) (hrad i j) h (E i) (E j)
    have hy : (E i).point ∈ arcPrefix (a i) (E i).parameter ∩
        arcPrefix (a j) (E j).parameter :=
      ⟨⟨(E i).parameter,⟨unitInterval.nonneg',le_rfl⟩,rfl⟩,
        ⟨(E j).parameter,⟨unitInterval.nonneg',le_rfl⟩,he.symm⟩⟩
    exact firstExit_ne_start (E i) ((hmeet.le hy).trans (ha i).symm)
  refine ⟨E,?_,?_,?_⟩
  · intro i j
    rcases hsep (i,j) with h | h
    · exact ⟨fun _ => firstExit_sameGerm (ha i) (ha j) h (hrad i j) (E i) (E j),
        fun _ => ⟨R (i,j),hR (i,j),h⟩⟩
    · exact ⟨fun he => (hdis i j h he).elim,fun he => (hneq i j h he).elim⟩
  · intro i j he
    rcases hsep (i,j) with h | h
    · exact firstExit_prefix_eq (ha i) (ha j) h (hrad i j) (E i) (E j)
    · exact (hdis i j h he).elim
  · intro i j he
    rcases hsep (i,j) with h | h
    · exact (he ⟨R (i,j),hR (i,j),h⟩).elim
    · exact firstExit_prefix_meet (ha i) (ha j) (hrad i j) h (E i) (E j)

/-- An actual prefix is a simple arc in the upstream vocabulary. -/
theorem firstExit_prefix_arc {a : Arc} {r : ℝ} (E : FirstExit a r) :
    Schoenflies.IsArcBetween (arcPrefix a E.parameter) a.start E.point := by
  classical
  let f : ℝ → Plane := fun t => if ht : t ∈ I then a.point ⟨t,ht⟩ else 0
  have hf (t : ℝ) (ht : t ∈ I) : f t = a.point ⟨t,ht⟩ := dif_pos ht
  have hc : ContinuousOn f I := by
    rw [continuousOn_iff_continuous_restrict]
    have he : Set.restrict I f = a.point := by funext t; exact hf t t.property
    rw [he]
    exact a.continuous
  have hi : InjOn f I := by
    intro s hs t ht h
    rw [hf s hs,hf t ht] at h
    exact congrArg Subtype.val (a.injective h)
  have hpos : 0 < E.parameter := by
    apply unitInterval.pos_iff_ne_zero.mpr
    intro he
    exact firstExit_ne_start E (congrArg a.point he)
  have ht : 0 < (E.parameter : ℝ) := hpos
  have hArc := Schoenflies.isArcBetween_subarc_of_injOn_I hc hi
    Schoenflies.zero_mem_I E.parameter.property (ne_of_lt ht)
  rw [uIcc_of_le ht.le] at hArc
  have he : f '' Icc 0 (E.parameter : ℝ) = arcPrefix a E.parameter := by
    ext y
    constructor
    · rintro ⟨t,ht,rfl⟩
      have htI : t ∈ I := ⟨ht.1,ht.2.trans E.parameter.property.2⟩
      exact ⟨⟨t,htI⟩,⟨ht.1,ht.2⟩,(hf t htI).symm⟩
    · rintro ⟨t,ht,rfl⟩
      exact ⟨t,ht,hf t t.property⟩
  rw [he,hf 0 Schoenflies.zero_mem_I,hf _ E.parameter.property] at hArc
  exact hArc

/-- The two actual first-exit prefixes of a Jordan boundary form one
crosscut of the small disk. All non-endpoints lie strictly inside the
disk, regardless of returns by the untruncated boundary. -/
theorem firstExit_pair_crosscut {D : Three} {c : Placement} {x : Plane}
    {i : Fin 3} {r : ℝ} (G : BoundaryGerms D c x i)
    (E : FirstExit G.incoming r) (F : FirstExit G.outgoing r) :
    Schoenflies.IsArcBetween
      (arcPrefix G.incoming E.parameter ∪ arcPrefix G.outgoing F.parameter) E.point F.point ∧
    (arcPrefix G.incoming E.parameter ∪ arcPrefix G.outgoing F.parameter) \
        {E.point,F.point} ⊆ Metric.ball x r := by
  have hA := (firstExit_prefix_arc E).reverse
  have hB := firstExit_prefix_arc F
  rw [G.incomingStart] at hA
  rw [G.outgoingStart] at hB
  refine ⟨hA.concatenate hB (fun y hy hz =>
    G.meet.le ⟨image_subset_range _ _ hy,image_subset_range _ _ hz⟩),?_⟩
  rintro y ⟨hy,hn⟩
  rcases hy with hy | hy
  · have hd := firstExit_prefix_dist_le E hy
    rw [G.incomingStart] at hd
    refine Metric.mem_ball.mpr (lt_of_le_of_ne hd ?_)
    intro he
    apply hn
    exact Or.inl (firstExit_prefix_sphere_unique E hy (G.incomingStart.symm ▸ he))
  · have hd := firstExit_prefix_dist_le F hy
    rw [G.outgoingStart] at hd
    refine Metric.mem_ball.mpr (lt_of_le_of_ne hd ?_)
    intro he
    apply hn
    exact Or.inr (firstExit_prefix_sphere_unique F hy (G.outgoingStart.symm ▸ he))

/-- The first-exit pair exhausts the genuine boundary on some (possibly
much smaller) neighborhood of the vertex. This is the compact-tail
argument needed for a local chart; it does not assert exhaustion of
the original boundary on the entire first-exit disk. -/
theorem firstExit_pair_boundary_germ {D : Three} {c : Placement} {x : Plane}
    {i : Fin 3} {r : ℝ} (G : BoundaryGerms D c x i)
    (E : FirstExit G.incoming r) (F : FirstExit G.outgoing r) :
    ∃ δ : ℝ, 0 < δ ∧
      frontier (D.placed c i) ∩ Metric.ball x δ =
      (arcPrefix G.incoming E.parameter ∪ arcPrefix G.outgoing F.parameter) ∩
        Metric.ball x δ := by
  have ep : 0 < E.parameter := by
    apply unitInterval.pos_iff_ne_zero.mpr
    intro he
    exact firstExit_ne_start E (congrArg G.incoming.point he)
  have fp : 0 < F.parameter := by
    apply unitInterval.pos_iff_ne_zero.mpr
    intro he
    exact firstExit_ne_start F (congrArg G.outgoing.point he)
  obtain ⟨ρ,hρ,hA⟩ := arcPrefix_local G.incoming E.parameter ep
  obtain ⟨tau,htau,hB⟩ := arcPrefix_local G.outgoing F.parameter fp
  rw [G.incomingStart] at hA
  rw [G.outgoingStart] at hB
  obtain ⟨ε,hε,hG⟩ := G.exhausts
  refine ⟨min ε (min ρ tau),lt_min hε (lt_min hρ htau),subset_antisymm ?_ ?_⟩
  · rintro y ⟨hy,hyb⟩
    have h := (hG.le ⟨hy,Metric.ball_subset_ball (min_le_left _ _) hyb⟩).1
    have hm := Metric.ball_subset_ball (min_le_right ε (min ρ tau)) hyb
    refine ⟨?_,hyb⟩
    rcases h with h | h
    · exact Or.inl (hA ⟨h,Metric.ball_subset_ball (min_le_left _ _) hm⟩)
    · exact Or.inr (hB ⟨h,Metric.ball_subset_ball (min_le_right _ _) hm⟩)
  · rintro y ⟨hy,hyb⟩
    exact ⟨hy.elim (fun h => G.incomingBoundary (image_subset_range _ _ h))
      (fun h => G.outgoingBoundary (image_subset_range _ _ h)),hyb⟩

/-- The oriented angle in a single full turn is determined uniquely
by the two trigonometric equations. -/
theorem exitAngle_unique {u v : ℝ}
    (hu : 0 < u) (hu' : u < 2 * Real.pi) (hv : 0 < v) (hv' : v < 2 * Real.pi)
    (hc : Real.cos u = Real.cos v) (hs : Real.sin u = Real.sin v) : u = v := by
  have h : Real.cos (u-v) = 1 := by
    rw [Real.cos_sub,hc,hs]
    nlinarith [Real.sin_sq_add_cos_sq v]
  have he := (Real.cos_eq_one_iff_of_lt_of_lt
    (show -(2 * Real.pi) < u-v by linarith)
    (show u-v < 2 * Real.pi by linarith)).mp h
  linarith

/-- The numerical angle is unchanged by a positive isometry and by a
negative isometry with reversed traversal. This is the metric part
of the orientation law, separate from the actual interior-side test. -/
theorem exitAngle_motion_positive {x p q : Plane} {r u v : ℝ}
    (g : Plane ≃ᵢ Plane) (hg : motionDet g = 1) (hr : 0 < r)
    (hu : 0 < u) (hu' : u < 2 * Real.pi) (hv : 0 < v) (hv' : v < 2 * Real.pi)
    (hc : exitDot x p q = r^2 * Real.cos u)
    (hs : exitDet x p q = r^2 * Real.sin u)
    (hc' : exitDot (g x) (g p) (g q) = r^2 * Real.cos v)
    (hs' : exitDet (g x) (g p) (g q) = r^2 * Real.sin v) : u = v := by
  rw [motion_exitDot,hc] at hc'
  rw [motion_exitDet,hg,one_mul,hs] at hs'
  exact exitAngle_unique hu hu' hv hv'
    (mul_left_cancel₀ (pow_ne_zero 2 (ne_of_gt hr)) hc')
    (mul_left_cancel₀ (pow_ne_zero 2 (ne_of_gt hr)) hs')

theorem exitAngle_motion_negative {x p q : Plane} {r u v : ℝ}
    (g : Plane ≃ᵢ Plane) (hg : motionDet g = -1) (hr : 0 < r)
    (hu : 0 < u) (hu' : u < 2 * Real.pi) (hv : 0 < v) (hv' : v < 2 * Real.pi)
    (hc : exitDot x p q = r^2 * Real.cos u)
    (hs : exitDet x p q = r^2 * Real.sin u)
    (hc' : exitDot (g x) (g q) (g p) = r^2 * Real.cos v)
    (hs' : exitDet (g x) (g q) (g p) = r^2 * Real.sin v) : u = v := by
  have hd : exitDot x q p = exitDot x p q := by unfold exitDot; ring
  rw [motion_exitDot,hd,hc] at hc'
  rw [motion_reversed_exitDet,hg,neg_neg,one_mul,hs] at hs'
  exact exitAngle_unique hu hu' hv hv'
    (mul_left_cancel₀ (pow_ne_zero 2 (ne_of_gt hr)) hc')
    (mul_left_cancel₀ (pow_ne_zero 2 (ne_of_gt hr)) hs')



/-! ### Connectivity of the actual face link, including the unbounded face -/

/-- Punctured contact, phrased in the ambient topology: the two closed
sets have common points other than x arbitrarily close to x. -/
def LocalContactAt (x : Plane) (A B : Set Plane) : Prop :=
  x ∈ closure ((A ∩ B) \ {x})

theorem localContactAt_symm {x : Plane} {A B : Set Plane}
    (h : LocalContactAt x A B) : LocalContactAt x B A := by
  simpa only [LocalContactAt,inter_comm B A] using h

/-- A reusable connected-link lemma for a finite closed cover of the
plane. Any partition of the faces that has an actual arc from x on
each side has a punctured contact across the partition. Connectedness
of the small circle suffices: no finite circle-intersection assumption. -/
theorem finite_closed_cover_link_connected {ι : Type*} [Finite ι]
    (P : ι → Set Plane) (hclosed : ∀ i, IsClosed (P i))
    (hcover : (⋃ i, P i) = univ) (L : Set ι) {i j : ι}
    (hi : i ∈ L) (hj : j ∉ L) {x : Plane}
    (a b : Arc) (ha : a.start = x) (hb : b.start = x)
    (haP : a.carrier ⊆ P i) (hbP : b.carrier ⊆ P j) :
    ∃ k ∈ L, ∃ l ∉ L, LocalContactAt x (P k) (P l) := by
  classical
  let A : Set Plane := ⋃ k : {k : ι // k ∈ L}, P k.val
  let B : Set Plane := ⋃ l : {l : ι // l ∉ L}, P l.val
  have hAc : IsClosed A := isClosed_iUnion_of_finite fun k => hclosed k.val
  have hBc : IsClosed B := isClosed_iUnion_of_finite fun l => hclosed l.val
  have hAB : A ∪ B = univ := by
    apply eq_univ_of_forall
    intro y
    obtain ⟨k,hk⟩ := mem_iUnion.mp (hcover.ge (mem_univ y))
    by_cases hkL : k ∈ L
    · exact Or.inl (mem_iUnion.mpr ⟨⟨k,hkL⟩,hk⟩)
    · exact Or.inr (mem_iUnion.mpr ⟨⟨k,hkL⟩,hk⟩)
  have hrank : 1 < Module.rank ℝ Plane := by
    rw [← Module.finrank_eq_rank]
    norm_num [finrank_euclideanSpace_fin]
  have hcontact : LocalContactAt x A B := by
    unfold LocalContactAt
    rw [Metric.mem_closure_iff]
    intro ε hε
    have hda : 0 < dist a.finish a.start :=
      dist_pos.mpr (arc_start_ne_finish a).symm
    have hdb : 0 < dist b.finish b.start :=
      dist_pos.mpr (arc_start_ne_finish b).symm
    let r := min ε (min (dist a.finish a.start) (dist b.finish b.start)) / 2
    have hr : 0 < r := half_pos (lt_min hε (lt_min hda hdb))
    have hr' : r < min ε (min (dist a.finish a.start) (dist b.finish b.start)) :=
      half_lt_self (lt_min hε (lt_min hda hdb))
    have hrε : r < ε := hr'.trans_le (min_le_left _ _)
    have hrab := hr'.le.trans (min_le_right ε (min (dist a.finish a.start) (dist b.finish b.start)))
    obtain ⟨E⟩ := firstExit_exists a hr (hrab.trans (min_le_left _ _))
    obtain ⟨F⟩ := firstExit_exists b hr (hrab.trans (min_le_right _ _))
    have hEa : E.point ∈ A := mem_iUnion.mpr ⟨⟨i,hi⟩,haP ⟨E.parameter,rfl⟩⟩
    have hFb : F.point ∈ B := mem_iUnion.mpr ⟨⟨j,hj⟩,hbP ⟨F.parameter,rfl⟩⟩
    have hEs : E.point ∈ Metric.sphere x r := by
      rw [← ha]
      exact Metric.mem_sphere.mpr E.distance
    have hFs : F.point ∈ Metric.sphere x r := by
      rw [← hb]
      exact Metric.mem_sphere.mpr F.distance
    obtain ⟨y,hy,hyA,hyB⟩ := isPreconnected_closed_iff.mp
      (isPreconnected_sphere hrank x r) A B hAc hBc
      (by rw [hAB]; exact subset_univ _)
      ⟨E.point,hEs,hEa⟩ ⟨F.point,hFs,hFb⟩
    have hyd := Metric.mem_sphere.mp hy
    refine ⟨y,⟨⟨hyA,hyB⟩,?_⟩,?_⟩
    · intro he
      change y = x at he
      rw [he,dist_self] at hyd
      exact (ne_of_gt hr) hyd.symm
    · rw [dist_comm,hyd]
      exact hrε
  have hdecomp : (A ∩ B) \ {x} =
      ⋃ k : {k : ι // k ∈ L}, ⋃ l : {l : ι // l ∉ L},
        (P k.val ∩ P l.val) \ {x} := by
    ext y
    constructor
    · rintro ⟨⟨hyA,hyB⟩,hne⟩
      obtain ⟨k,hk⟩ := mem_iUnion.mp hyA
      obtain ⟨l,hl⟩ := mem_iUnion.mp hyB
      exact mem_iUnion.mpr ⟨k,mem_iUnion.mpr ⟨l,⟨⟨hk,hl⟩,hne⟩⟩⟩
    · intro hy
      obtain ⟨k,hk⟩ := mem_iUnion.mp hy
      obtain ⟨l,hl⟩ := mem_iUnion.mp hk
      exact ⟨⟨mem_iUnion.mpr ⟨k,hl.1.1⟩,mem_iUnion.mpr ⟨l,hl.1.2⟩⟩,hl.2⟩
  unfold LocalContactAt at hcontact
  rw [hdecomp,closure_iUnion_of_finite] at hcontact
  obtain ⟨k,hk⟩ := mem_iUnion.mp hcontact
  rw [closure_iUnion_of_finite] at hk
  obtain ⟨l,hl⟩ := mem_iUnion.mp hk
  exact ⟨k.val,k.property,l.val,l.property,hl⟩

/-- The extra face is the closed exterior, not a fourth piece. -/
abbrev LinkFace := Option (Fin 3)

def linkFaceRegion (D : Three) (c : Placement) : LinkFace → Set Plane
  | none => (interior (outerRegion c))ᶜ
  | some i => D.placed c i

def linkFaceIncident (D : Three) (c : Placement) (x : Plane) : LinkFace → Prop
  | none => x ∈ frontier (outerRegion c)
  | some i => i ∈ actualOwners D c x

theorem linkFace_closed (D : Three) (c : Placement) (f : LinkFace) :
    IsClosed (linkFaceRegion D c f) := by
  cases f with
  | none => exact isOpen_interior.isClosed_compl
  | some i => exact placedClosed D c i

theorem linkFace_cover (D : Three) (c : Placement) :
    (⋃ f : LinkFace, linkFaceRegion D c f) = univ := by
  apply eq_univ_of_forall
  intro y
  by_cases hy : y ∈ interior (outerRegion c)
  · obtain ⟨i,hi⟩ := mem_iUnion.mp ((placedCover D c).ge (interior_subset hy))
    exact mem_iUnion.mpr ⟨some i,hi⟩
  · exact mem_iUnion.mpr ⟨none,hy⟩

theorem linkFace_incident_of_mem {D : Three} {c : Placement} {x : Plane}
    (h : (actualOwners D c x).Nonempty) {f : LinkFace}
    (hf : x ∈ linkFaceRegion D c f) : linkFaceIncident D c x f := by
  obtain ⟨i,hi⟩ := h
  have hiP := frontierPlacedSubset D c i ((mem_actualOwners D c x i).mp hi)
  cases f with
  | none =>
    change x ∈ frontier (outerRegion c)
    rw [(outerClosed D c).frontier_eq]
    exact ⟨placedSubset D c i hiP,hf⟩
  | some j =>
    change j ∈ actualOwners D c x
    by_cases hji : j = i
    · rwa [hji]
    · exact (mem_actualOwners D c x j).mpr (common_point_frontier hji hf hiP)

theorem linkFace_incident_arc {D : Three} {c : Placement} {x : Plane}
    {f : LinkFace} (hf : linkFaceIncident D c x f) :
    ∃ a : Arc, a.start = x ∧ a.carrier ⊆ linkFaceRegion D c f := by
  cases f with
  | none =>
    change x ∈ frontier (outerRegion c) at hf
    have hseg : ∃ y : Plane, x ≠ y ∧ segment ℝ x y ⊆ frontier (outerRegion c) := by
      cases c
      · exact triangle_frontier_segment hf
      · exact square_frontier_segment (Real.sqrt_pos.2 (Real.sqrt_pos.2 (by norm_num))) hf
    obtain ⟨y,hy,hsub⟩ := hseg
    refine ⟨straightSegmentArc x y hy,?_,?_⟩
    · change x + (0 : ℝ) • (y-x) = x
      simp
    · rw [straightSegmentArc_carrier]
      exact hsub.trans (fun _ hz => hz.2)
  | some i =>
    change i ∈ actualOwners D c x at hf
    obtain ⟨G⟩ := boundaryGerms_exists hf
    exact ⟨G.incoming,G.incomingStart,
      G.incomingBoundary.trans (frontierPlacedSubset D c i)⟩

/-- The actual local face graph (including the exterior) is connected
in the cut characterization of graph connectedness. The vertices are
precisely the incident faces, and edges are actual punctured contacts.
This rules out a disjoint union of local links. -/
theorem actual_face_link_connected {D : Three} {c : Placement} {x : Plane}
    (h : (actualOwners D c x).Nonempty) (L : Set LinkFace)
    {f g : LinkFace} (hf : linkFaceIncident D c x f)
    (hg : linkFaceIncident D c x g) (hfL : f ∈ L) (hgL : g ∉ L) :
    ∃ k ∈ L, ∃ l ∉ L, linkFaceIncident D c x k ∧ linkFaceIncident D c x l ∧
      LocalContactAt x (linkFaceRegion D c k) (linkFaceRegion D c l) := by
  obtain ⟨a,ha,haP⟩ := linkFace_incident_arc hf
  obtain ⟨b,hb,hbP⟩ := linkFace_incident_arc hg
  obtain ⟨k,hk,l,hl,hcontact⟩ := finite_closed_cover_link_connected
    (linkFaceRegion D c) (linkFace_closed D c) (linkFace_cover D c)
    L hfL hgL a b ha hb haP hbP
  have hkx : x ∈ linkFaceRegion D c k :=
    (linkFace_closed D c k).closure_eq.le
      (closure_mono (show (linkFaceRegion D c k ∩ linkFaceRegion D c l) \ {x} ⊆
        linkFaceRegion D c k from fun _ hy => hy.1.1) hcontact)
  have hlx : x ∈ linkFaceRegion D c l :=
    (linkFace_closed D c l).closure_eq.le
      (closure_mono (show (linkFaceRegion D c k ∩ linkFaceRegion D c l) \ {x} ⊆
        linkFaceRegion D c l from fun _ hy => hy.1.2) hcontact)
  exact ⟨k,hk,l,hl,linkFace_incident_of_mem h hkx,linkFace_incident_of_mem h hlx,hcontact⟩

/-- A punctured contact between actual arcs is a common germ, not an
accumulation of independent crossings of two arbitrary curves. -/
theorem actual_arc_contact_sameGerm {D : Three} {c : Placement} {x : Plane}
    (T : TwoCuts (outerRegion c) (D.placed c)) {i j : Fin 3} {a b : Arc}
    (ha : a.start = x) (hb : b.start = x)
    (hA : a.carrier ⊆ frontier (D.placed c i))
    (hB : b.carrier ⊆ frontier (D.placed c j))
    (h : LocalContactAt x a.carrier b.carrier) : SameGermAt x a b := by
  rcases actualGerms_equal_or_disjoint T ha hb hA hB with he | ⟨δ,hδ,hd⟩
  · exact he
  · obtain ⟨y,hy,hyD⟩ := Metric.mem_closure_iff.mp h δ hδ
    have hyb : y ∈ Metric.ball x δ := Metric.mem_ball.mpr (by rwa [dist_comm])
    exact (hy.2 (hd y hyb hy.1.1 hy.1.2)).elim

/-- Every edge between two actual owner vertices in the contact graph
is realized by one of their two actual boundary germs. -/
theorem actual_face_contact_matches_germ {D : Three} {c : Placement} {x : Plane}
    (T : TwoCuts (outerRegion c) (D.placed c)) {i j : Fin 3} (hij : i ≠ j)
    (G : BoundaryGerms D c x i) (H : BoundaryGerms D c x j)
    (h : LocalContactAt x (D.placed c i) (D.placed c j)) :
    (SameGermAt x G.incoming H.incoming ∨ SameGermAt x G.incoming H.outgoing) ∨
      (SameGermAt x G.outgoing H.incoming ∨ SameGermAt x G.outgoing H.outgoing) := by
  obtain ⟨ρ,hρ,hG⟩ := G.exhausts
  obtain ⟨tau,htau,hH⟩ := H.exhausts
  have h' : LocalContactAt x (G.incoming.carrier ∪ G.outgoing.carrier)
      (H.incoming.carrier ∪ H.outgoing.carrier) := by
    unfold LocalContactAt
    rw [Metric.mem_closure_iff]
    intro ε hε
    obtain ⟨y,hy,hyD⟩ := Metric.mem_closure_iff.mp h
      (min ε (min ρ tau)) (lt_min hε (lt_min hρ htau))
    have hyb : y ∈ Metric.ball x (min ε (min ρ tau)) :=
      Metric.mem_ball.mpr (by rwa [dist_comm])
    have hym := Metric.ball_subset_ball (min_le_right ε (min ρ tau)) hyb
    have hi := common_point_frontier hij hy.1.1 hy.1.2
    have hj := common_point_frontier hij.symm hy.1.2 hy.1.1
    exact ⟨y,⟨⟨(hG.le ⟨hi,Metric.ball_subset_ball (min_le_left _ _) hym⟩).1,
      (hH.le ⟨hj,Metric.ball_subset_ball (min_le_right _ _) hym⟩).1⟩,hy.2⟩,
      hyD.trans_le (min_le_left _ _)⟩
  have heq : ((G.incoming.carrier ∪ G.outgoing.carrier) ∩
        (H.incoming.carrier ∪ H.outgoing.carrier)) \ {x} =
      (((G.incoming.carrier ∩ H.incoming.carrier) \ {x}) ∪
        ((G.incoming.carrier ∩ H.outgoing.carrier) \ {x})) ∪
      (((G.outgoing.carrier ∩ H.incoming.carrier) \ {x}) ∪
        ((G.outgoing.carrier ∩ H.outgoing.carrier) \ {x})) := by
    ext y
    simp only [mem_sdiff,mem_inter_iff,mem_union]
    tauto
  unfold LocalContactAt at h'
  rw [heq,closure_union,closure_union,closure_union] at h'
  rcases h' with (h' | h') | (h' | h')
  · exact Or.inl (Or.inl (actual_arc_contact_sameGerm T G.incomingStart H.incomingStart
      G.incomingBoundary H.incomingBoundary h'))
  · exact Or.inl (Or.inr (actual_arc_contact_sameGerm T G.incomingStart H.outgoingStart
      G.incomingBoundary H.outgoingBoundary h'))
  · exact Or.inr (Or.inl (actual_arc_contact_sameGerm T G.outgoingStart H.incomingStart
      G.outgoingBoundary H.incomingBoundary h'))
  · exact Or.inr (Or.inr (actual_arc_contact_sameGerm T G.outgoingStart H.outgoingStart
      G.outgoingBoundary H.outgoingBoundary h'))


end CurvedDudeney.Alpha
