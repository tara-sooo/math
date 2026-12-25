import Schoenflies.Graph.Redrawing

/-!
# A simultaneous polygonal connector between round vertex disks

The two endpoint disks are Euclidean, so their trims commute with *all*
plane isometries.  A single simple polygonal arc fits every one of a
finite list of moved open tubes. Its only contacts with either closed
disk are its specified endpoints. Neither a tangent of the old arc nor
polygonality of that arc is assumed.

The auxiliary lemmas and the connector construction here are original;
the final simple-path extraction uses Álvaro Begué's Apache-2.0
`Schoenflies.PolyReaches.exists_arcList` by import.
-/

noncomputable section
open Metric Set Schoenflies
open scoped RealInnerProductSpace

namespace CurvedJ3.PolyReplace

/-- Any preconnected set whose nearby points can be joined inside a
common carrier has all its points polygonally joined in that carrier.
The carrier need not be open and can be larger than the traced set. -/
theorem reaches_of_local_on {K S : Set Plane} (hK : IsPreconnected K)
    (hloc : ∀ p ∈ K, ∃ U : Set Plane, IsOpen U ∧ p ∈ U ∧
      ∀ q ∈ U ∩ K, PolyReaches S p q)
    {x y : Plane} (hx : x ∈ K) (hy : y ∈ K) : PolyReaches S x y := by
  classical
  choose! U hU hmem hpath using hloc
  have hxs : x ∈ S := (hpath x hx x ⟨hmem x hx,hx⟩).left_mem
  let R := {w : Plane | w ∈ K ∧ PolyReaches S x w}
  let A := ⋃ w ∈ R, U w
  let B := ⋃ w ∈ K \ R, U w
  have hA : IsOpen A := isOpen_iUnion fun w => isOpen_iUnion fun hw => hU w hw.1
  have hB : IsOpen B := isOpen_iUnion fun w => isOpen_iUnion fun hw => hU w hw.1
  by_contra hn
  have hxR : x ∈ R := ⟨hx, .refl hxs⟩
  have hyNR : y ∈ K \ R := ⟨hy, fun h => hn h.2⟩
  obtain ⟨z, hzK, hzA, hzB⟩ := hK A B hA hB (fun w hw => by
    by_cases hs : w ∈ R
    · exact Or.inl (mem_iUnion₂.mpr ⟨w,hs,hmem w hw⟩)
    · exact Or.inr (mem_iUnion₂.mpr ⟨w,⟨hw,hs⟩,hmem w hw⟩))
    ⟨x,hx,mem_iUnion₂.mpr ⟨x,hxR,hmem x hx⟩⟩
    ⟨y,hy,mem_iUnion₂.mpr ⟨y,hyNR,hmem y hy⟩⟩
  obtain ⟨u,hu,hzu⟩ := mem_iUnion₂.mp hzA
  obtain ⟨v,hv,hzv⟩ := mem_iUnion₂.mp hzB
  exact hv.2 ⟨hv.1,(hu.2.trans (hpath u hu.1 z ⟨hzu,hzK⟩)).trans
    (hpath v hv.1 z ⟨hzv,hzK⟩).symm⟩

/-- A segment pointing strictly outward at its near endpoint runs
strictly further from the center everywhere except at that endpoint. -/
theorem outward_segment {x z c : Plane}
    (h : 0 < ⟪x-c,z-x⟫) {w : Plane} (hw : w ∈ segment ℝ x z) :
    w = x ∨ dist x c < dist w c := by
  rw [segment_eq_image' ℝ x z] at hw
  obtain ⟨t,ht,rfl⟩ := hw
  rcases eq_or_lt_of_le ht.1 with he | hp
  · left; simp [← he]
  · right
    rw [dist_eq_norm,dist_eq_norm,
      show x + t • (z-x) - c = (x-c) + t • (z-x) by abel]
    have hsq := norm_add_sq_real (x-c) (t • (z-x))
    rw [real_inner_smul_right] at hsq
    have hj := mul_pos hp h
    nlinarith [sq_nonneg ‖t • (z-x)‖, norm_nonneg (x-c),
      norm_nonneg ((x-c) + t • (z-x))]

/-- Near a designated point `p` on a round disk, any point strictly
outside the disk can be polygonally joined to `p` in `W`, touching the
closed disk at `p` only. A common outward anchor works for all sufficiently
nearby points, even when their secants approach tangentially. -/
theorem local_round_port {c p : Plane} {r : ℝ} (hr : 0 < r)
    (hp : dist p c = r) {W : Set Plane} (hW : IsOpen W) (hpW : p ∈ W) :
    ∃ U : Set Plane, IsOpen U ∧ p ∈ U ∧
      ∀ x ∈ U, (x = p ∨ r < dist x c) →
        PolyReaches (W ∩ insert p (closedBall c r)ᶜ) p x := by
  obtain ⟨ε,hε,hball⟩ := Metric.isOpen_iff.mp hW p hpW
  let s := ε / (2*r)
  have hs : 0 < s := div_pos hε (by positivity)
  let z := p + s • (p-c)
  have hn : ‖p-c‖ = r := by simpa only [dist_eq_norm] using hp
  have hz : z ∈ ball p ε := by
    rw [mem_ball, dist_eq_norm, show z-p = s • (p-c) by dsimp [z]; abel,
      norm_smul, Real.norm_eq_abs, abs_of_pos hs, hn]
    change ε / (2*r) * r < ε
    have ht : ε / (2*r) * r = ε/2 := by field_simp
    linarith
  let U := ball p ε ∩ {x : Plane | 0 < ⟪x-c,z-x⟫}
  have hU : IsOpen U := isOpen_ball.inter (isOpen_lt continuous_const (by fun_prop))
  have hpU : p ∈ U := by
    refine ⟨mem_ball_self hε,?_⟩
    change 0 < ⟪p-c,z-p⟫
    rw [show z-p = s • (p-c) by dsimp [z]; abel,real_inner_smul_right,
      real_inner_self_eq_norm_sq, hn]
    positivity
  have bridge (x : Plane) (hx : x ∈ U) (hx' : x = p ∨ r < dist x c) :
      PolyReaches (W ∩ insert p (closedBall c r)ᶜ) x z := by
    apply PolyReaches.of_segment
    intro w hw
    refine ⟨hball ((convex_ball p ε).segment_subset hx.1 hz hw),?_⟩
    rcases outward_segment hx.2 hw with rfl | hgt
    · rcases hx' with rfl | hgt
      · exact mem_insert _ _
      · exact mem_insert_of_mem _ (not_le_of_gt hgt)
    · apply mem_insert_of_mem
      change ¬ dist w c ≤ r
      rcases hx' with rfl | hx'
      · exact not_le_of_gt (hp ▸ hgt)
      · exact not_le_of_gt (lt_trans hx' hgt)
  exact ⟨U,hU,hpU,fun x hx hx' =>
    (bridge p hpU (Or.inl rfl)).trans (bridge x hx hx').symm⟩

/-- Single-tube version. The compact middle arc can be replaced by an
arbitrary *preconnected* old trace with the same one-point disk contacts.
No open-arc chart, differentiability or boundary measure assumption. -/
theorem round_port_connector {K W : Set Plane} (hconn : IsPreconnected K)
    (hW : IsOpen W) (hKW : K ⊆ W) {a b p q : Plane} {r s : ℝ}
    (hr : 0 < r) (hs : 0 < s)
    (hd : Disjoint (closedBall a r) (closedBall b s))
    (hp : p ∈ K) (hq : q ∈ K)
    (hpa : dist p a = r) (hqb : dist q b = s)
    (hKp : ∀ x ∈ K, dist x a ≤ r → x = p)
    (hKq : ∀ x ∈ K, dist x b ≤ s → x = q) :
    ∃ t : List Plane, IsArcList (p :: t) ∧ lastP p t = q ∧
      poly (p :: t) ⊆ W ∧
      poly (p :: t) ∩ closedBall a r = {p} ∧
      poly (p :: t) ∩ closedBall b s = {q} := by
  let S := W ∩ (insert p (closedBall a r)ᶜ ∩ insert q (closedBall b s)ᶜ)
  have hpA : p ∈ closedBall a r := hpa.le
  have hqB : q ∈ closedBall b s := hqb.le
  have hpB : p ∉ closedBall b s := fun h => Set.disjoint_left.mp hd hpA h
  have hqA : q ∉ closedBall a r := fun h => Set.disjoint_left.mp hd h hqB
  have hloc (w : Plane) (hw : w ∈ K) :
      ∃ U : Set Plane, IsOpen U ∧ w ∈ U ∧ ∀ x ∈ U ∩ K, PolyReaches S w x := by
    by_cases e : w=p
    · subst w
      obtain ⟨U,hU,hpU,h⟩ := local_round_port hr hpa
        (hW.inter isClosed_closedBall.isOpen_compl) ⟨hKW hp,hpB⟩
      refine ⟨U,hU,hpU,?_⟩
      intro x hx
      have hxp : x = p ∨ r < dist x a := by
        by_cases hsmall : dist x a ≤ r
        · exact Or.inl (hKp x hx.2 hsmall)
        · exact Or.inr (lt_of_not_ge hsmall)
      exact (h x hx.1 hxp).mono fun _ h => ⟨h.1.1,h.2,mem_insert_of_mem _ h.1.2⟩
    by_cases f : w=q
    · subst w
      obtain ⟨U,hU,hqU,h⟩ := local_round_port hs hqb
        (hW.inter isClosed_closedBall.isOpen_compl) ⟨hKW hq,hqA⟩
      refine ⟨U,hU,hqU,?_⟩
      intro x hx
      have hxq : x = q ∨ s < dist x b := by
        by_cases hsmall : dist x b ≤ s
        · exact Or.inl (hKq x hx.2 hsmall)
        · exact Or.inr (lt_of_not_ge hsmall)
      exact (h x hx.1 hxq).mono fun _ h => ⟨h.1.1,mem_insert_of_mem _ h.1.2,h.2⟩
    let O := W ∩ ((closedBall a r)ᶜ ∩ (closedBall b s)ᶜ)
    have ho : IsOpen O := hW.inter (isClosed_closedBall.isOpen_compl.inter
      isClosed_closedBall.isOpen_compl)
    have hwO : w ∈ O := ⟨hKW hw,fun h => e (hKp w hw h),fun h => f (hKq w hw h)⟩
    obtain ⟨R,hR,hRO⟩ := Metric.isOpen_iff.mp ho w hwO
    refine ⟨ball w R,isOpen_ball,mem_ball_self hR,?_⟩
    intro x hx
    apply PolyReaches.of_segment
    intro z hz
    have hzO := hRO ((convex_ball w R).segment_subset (mem_ball_self hR) hx.1 hz)
    exact ⟨hzO.1,mem_insert_of_mem _ hzO.2.1,mem_insert_of_mem _ hzO.2.2⟩
  have hrch := reaches_of_local_on hconn hloc hp hq
  obtain ⟨t,hlist,hsub,ht⟩ := hrch.exists_arcList
  have hpm : p ∈ poly (p :: t) := head_mem_poly (List.cons_ne_nil p t)
  have hqm : q ∈ poly (p :: t) := ht ▸ lastP_mem_poly p t
  refine ⟨t,hlist,ht,fun x hx => (hsub hx).1,?_,?_⟩
  · ext x
    constructor
    · rintro ⟨hx,hxA⟩
      exact (mem_insert_iff.mp (hsub hx).2.1).elim id fun h => False.elim (h hxA)
    · rintro rfl
      exact ⟨hpm,hpA⟩
  · ext x
    constructor
    · rintro ⟨hx,hxB⟩
      exact (mem_insert_iff.mp (hsub hx).2.2).elim id fun h => False.elim (h hxB)
    · rintro rfl
      exact ⟨hqm,hqB⟩

/-- Construct *one* list whose images meet all the occurrence-wise tube
constraints simultaneously. Finite intersections are open even if
different occurrences of the same arc have different neighborhoods. -/
theorem synchronous_round_connector {ι : Type*} [Finite ι]
    (g : ι → Plane ≃ᵢ Plane) (W : ι → Set Plane) (hW : ∀ i, IsOpen (W i))
    {K : Set Plane} (hconn : IsPreconnected K) (hfit : ∀ i, g i '' K ⊆ W i)
    {a b p q : Plane} {r s : ℝ} (hr : 0 < r) (hs : 0 < s)
    (hd : Disjoint (closedBall a r) (closedBall b s)) (hp : p ∈ K) (hq : q ∈ K)
    (hpa : dist p a = r) (hqb : dist q b = s)
    (hKp : ∀ x ∈ K, dist x a ≤ r → x = p)
    (hKq : ∀ x ∈ K, dist x b ≤ s → x = q) :
    ∃ t : List Plane, IsArcList (p :: t) ∧ lastP p t = q ∧
      (∀ i, g i '' poly (p :: t) ⊆ W i) ∧
      poly (p :: t) ∩ closedBall a r = {p} ∧
      poly (p :: t) ∩ closedBall b s = {q} := by
  let O := ⋂ i, g i ⁻¹' W i
  have ho : IsOpen O := isOpen_iInter_of_finite fun i => (hW i).preimage (g i).continuous
  have hKO : K ⊆ O := fun x hx => mem_iInter.mpr fun i => hfit i ⟨x,hx,rfl⟩
  obtain ⟨t,hL,hl,hSO,hA,hB⟩ := round_port_connector hconn ho hKO hr hs hd hp hq
    hpa hqb hKp hKq
  refine ⟨t,hL,hl,?_,hA,hB⟩
  rintro i _ ⟨x,hx,rfl⟩
  exact mem_iInter.mp (hSO hx) i

end CurvedJ3.PolyReplace

#print axioms CurvedJ3.PolyReplace.synchronous_round_connector
