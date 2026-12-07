import CurvedDudeney.Alpha.EnumerationFree

set_option autoImplicit false
noncomputable section
namespace CurvedDudeney.Alpha
open Set unitInterval
open Schoenflies (IsLoop IsArcBetween concatenate concatenate_of_le sideRight sideTop sideLeft sideBottom cornerSE cornerSW cornerNE isArcBetween_sideRight isArcBetween_upperSides upperSides_meet_lowerSides mem_sideRight isArcBetween_sideBottom sideBottom_meet_sideRight mem_sideBottom jordan_schoenflies_of_homeomorph)

 /-- Relative Schoenflies straightening with the two actual endpoints fixed
 as the specified model endpoints. -/
theorem straighten_arc_endpoints {P A : Set Plane} {p q : Plane}
    (hP : Schoenflies.IsArcBetween P p q) (hA : Schoenflies.IsArcBetween A q p)
    (hmeet : ∀ z ∈ P, z ∈ A → z = p ∨ z = q) :
    ∃ H : Plane ≃ₜ Plane, H '' P = Schoenflies.sideBottom ∧ H p = cornerSW ∧ H q = cornerSE := by
  obtain ⟨f, hfc, hfi, hfP, hf0, hf1⟩ := hP
  obtain ⟨g, hgc, hgi, hgA, hg0, hg1⟩ := hA
  have hmid : f 1 = g 0 := hf1.trans hg0.symm
  have hclose : g 1 = f 0 := hg1.trans hf0.symm
  have hloop : IsLoop (concatenate f g) := IsLoop.concatenate hfc hfi hgc hgi hmid hclose
    (by
      intro z hz hz'
      rw [hfP] at hz
      rw [hgA] at hz'
      simpa only [hf0, hf1] using hmeet z hz hz')
  have htail : IsArcBetween (sideRight ∪ (sideTop ∪ sideLeft)) cornerSE cornerSW :=
    isArcBetween_sideRight.concatenate isArcBetween_upperSides (by
      intro z hz hz'
      rcases upperSides_meet_lowerSides z hz' (Or.inr hz) with he | he
      · exact he
      · exfalso
        subst z
        have hh := mem_sideRight.mp hz
        norm_num [cornerSW, Schoenflies.Plane.mk] at hh)
  obtain ⟨u, huc, hui, huP, hu0, hu1⟩ := isArcBetween_sideBottom
  obtain ⟨v, hvc, hvi, hvA, hv0, hv1⟩ := htail
  have hmid' : u 1 = v 0 := hu1.trans hv0.symm
  have hclose' : v 1 = u 0 := hv1.trans hu0.symm
  have hloop' : IsLoop (concatenate u v) := IsLoop.concatenate huc hui hvc hvi hmid' hclose'
    (by
      intro z hz hz'
      rw [huP] at hz
      rw [hvA] at hz'
      rw [hu0, hu1]
      rcases hz' with hz' | hz'
      · exact Or.inr (sideBottom_meet_sideRight z hz hz')
      · rcases upperSides_meet_lowerSides z hz' (Or.inl hz) with he | he
        · exfalso
          subst z
          have hh := mem_sideBottom.mp hz
          norm_num [cornerNE, Schoenflies.Plane.mk] at hh
        · exact Or.inl he)
  obtain ⟨e, he⟩ := hloop.exists_homeomorph hloop'
  obtain ⟨H, hH⟩ := jordan_schoenflies_of_homeomorph
    ⟨concatenate f g, hloop, rfl⟩ ⟨concatenate u v, hloop', rfl⟩ e
  have hm (t : ℝ) (ht : t ∈ I) : H (f t) = u t := by
    have ht' : t / 2 ∈ I := ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have hle : t / 2 ≤ 1 / 2 := by linarith [ht.2]
    have heq := (hH ⟨concatenate f g (t / 2), mem_image_of_mem _ ht'⟩).trans (he _ ht')
    change H (concatenate f g (t / 2)) = concatenate u v (t / 2) at heq
    rw [concatenate_of_le hle, concatenate_of_le hle, show 2 * (t / 2) = t by ring] at heq
    exact heq
  refine ⟨H, ?_, ?_, ?_⟩
  · rw [← hfP, ← huP]
    ext z
    constructor
    · rintro ⟨_, ⟨t, ht, rfl⟩, rfl⟩
      exact ⟨t, ht, (hm t ht).symm⟩
    · rintro ⟨t, ht, rfl⟩
      exact ⟨f t, ⟨t, ht, rfl⟩, hm t ht⟩
  · rw [← hf0, ← hu0]
    exact hm 0 Schoenflies.zero_mem_I
  · rw [← hf1, ← hu1]
    exact hm 1 Schoenflies.one_mem_I

private theorem model_endpoint_bounds (y : Plane)
    (hy : y ∈ sideBottom) (hSW : y ≠ cornerSW) (hSE : y ≠ cornerSE) :
    -1 < y 0 ∧ y 0 < 1 := by
  have hc := mem_sideBottom.mp hy
  constructor
  · apply lt_of_le_of_ne (abs_le.mp hc.2).1
    intro he
    apply hSW
    ext j
    fin_cases j
    · change y 0 = -1
      exact he.symm
    · change y 1 = -1
      exact hc.1
  · apply lt_of_le_of_ne (abs_le.mp hc.2).2
    intro he
    apply hSE
    ext j
    fin_cases j
    · change y 0 = 1
      exact he
    · change y 1 = -1
      exact hc.1

private theorem model_ball_halves (y : Plane) (e : ℝ)
    (hball : Metric.ball y e ⊆ {z : Plane | -1 < z 0 ∧ z 0 < 1}) :
    ∃ U V : Set Plane, IsPreconnected U ∧ IsPreconnected V ∧
      Metric.ball y e \ sideBottom = U ∪ V := by
  have hlin : IsLinearMap ℝ (fun z : Plane => z 1) := by
    have heq : (fun z : Plane => z 1) = Eta.lin 0 1 := by
      funext z
      simp [Eta.lin]
    rw [heq]
    exact Eta.lin_linear 0 1
  let U : Set Plane := Metric.ball y e ∩ {z : Plane | z 1 < -1}
  let V : Set Plane := Metric.ball y e ∩ {z : Plane | -1 < z 1}
  have hUc : Convex ℝ U := (convex_ball _ _).inter (convex_halfSpace_lt hlin (-1))
  have hVc : Convex ℝ V := (convex_ball _ _).inter (convex_halfSpace_gt hlin (-1))
  refine ⟨U,V,hUc.isPreconnected,hVc.isPreconnected,?_⟩
  ext z
  constructor
  · rintro ⟨hz,hnot⟩
    have hb := hball hz
    have hn : z 1 ≠ -1 := fun h => hnot (mem_sideBottom.mpr
      ⟨h,abs_le.mpr ⟨hb.1.le,hb.2.le⟩⟩)
    rcases lt_or_gt_of_ne hn with hl | hg
    · exact Or.inl ⟨hz,hl⟩
    · exact Or.inr ⟨hz,hg⟩
  · rintro (⟨hz,hl⟩ | ⟨hz,hg⟩)
    · exact ⟨hz,fun h => (ne_of_lt hl) (mem_sideBottom.mp h).1⟩
    · exact ⟨hz,fun h => (ne_of_gt hg) (mem_sideBottom.mp h).1⟩

private theorem pullback_arc_halves (H : Plane ≃ₜ Plane)
    {P B U V : Set Plane} (hP : H '' P = sideBottom)
    (hparts : B \ sideBottom = U ∪ V) :
    H ⁻¹' B \ P = H.symm '' U ∪ H.symm '' V := by
  have hmem (y : Plane) : H y ∈ sideBottom ↔ y ∈ P := by
    rw [← hP]
    constructor
    · rintro ⟨z,hz,he⟩
      exact (H.injective he) ▸ hz
    · exact fun h => mem_image_of_mem H h
  ext y
  constructor
  · rintro ⟨hy,hn⟩
    have h := hparts.le ⟨hy,fun h => hn ((hmem y).mp h)⟩
    rcases h with hu | hv
    · exact Or.inl ⟨H y,hu,H.symm_apply_apply y⟩
    · exact Or.inr ⟨H y,hv,H.symm_apply_apply y⟩
  · intro h
    have h' : H y ∈ U ∪ V := by
      rcases h with ⟨z,hz,he⟩ | ⟨z,hz,he⟩
      · left
        rw [← he,H.apply_symm_apply]
        exact hz
      · right
        rw [← he,H.apply_symm_apply]
        exact hz
    have hh := hparts.ge h'
    exact ⟨hh.1,fun hp => hh.2 ((hmem y).mpr hp)⟩

/-- A local two-sided chart on an arbitrary embedded arc with a Jordan
completion. The neighborhood may be smaller than the original disk. -/
theorem relative_arc_chart {P A : Set Plane} {p q x : Plane}
    (hP : IsArcBetween P p q) (hA : IsArcBetween A q p)
    (hmeet : ∀ z ∈ P, z ∈ A → z = p ∨ z = q)
    (hx : x ∈ P) (hxp : x ≠ p) (hxq : x ≠ q)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ W U V : Set Plane, IsOpen W ∧ x ∈ W ∧ W ⊆ Metric.ball x δ ∧
      IsPreconnected U ∧ IsPreconnected V ∧ W \ P = U ∪ V := by
  obtain ⟨H,hH,hp,hq⟩ := straighten_arc_endpoints hP hA hmeet
  have hxB : H x ∈ sideBottom := hH.le (mem_image_of_mem H hx)
  have hnep : H x ≠ cornerSW := fun h => hxp (H.injective (h.trans hp.symm))
  have hneq : H x ≠ cornerSE := fun h => hxq (H.injective (h.trans hq.symm))
  have hb := model_endpoint_bounds (H x) hxB hnep hneq
  let N : Set Plane := (H.symm ⁻¹' Metric.ball x δ) ∩
    ({y : Plane | -1 < y 0} ∩ {y : Plane | y 0 < 1})
  have hc0 := PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) 0
  have hN : IsOpen N :=
    (Metric.isOpen_ball.preimage H.symm.continuous).inter
      ((isOpen_lt continuous_const hc0).inter (isOpen_lt hc0 continuous_const))
  have hxN : H x ∈ N := by
    refine ⟨?_,hb.1,hb.2⟩
    change H.symm (H x) ∈ Metric.ball x δ
    rw [H.symm_apply_apply]
    exact Metric.mem_ball_self hδ
  obtain ⟨e,he,hball⟩ := Metric.isOpen_iff.mp hN (H x) hxN
  have hs : Metric.ball (H x) e ⊆ {z : Plane | -1 < z 0 ∧ z 0 < 1} :=
    fun z hz => (hball hz).2
  obtain ⟨U,V,hU,hV,hparts⟩ := model_ball_halves (H x) e hs
  refine ⟨H ⁻¹' Metric.ball (H x) e,H.symm '' U,H.symm '' V,
    Metric.isOpen_ball.preimage H.continuous,Metric.mem_ball_self he,?_,
    hU.image _ H.symm.continuous.continuousOn,
    hV.image _ H.symm.continuous.continuousOn,
    pullback_arc_halves H hH hparts⟩
  intro y hy
  have hn := (hball hy).1
  change H.symm (H y) ∈ Metric.ball x δ at hn
  rwa [H.symm_apply_apply] at hn

/-- If a chart exhausts the local complement, then the two halves
are exactly the actual interior/exterior labels on a smaller ball. -/
theorem chart_labels {K P W U V : Set Plane} {x : Plane} {δ : ℝ}
    (hK : IsClosed K) (hreg : closure (interior K) = K)
    (hx : x ∈ frontier K) (hW : IsOpen W) (hxW : x ∈ W)
    (hsmall : W ⊆ Metric.ball x δ)
    (heq : frontier K ∩ Metric.ball x δ = P ∩ Metric.ball x δ)
    (hU : IsPreconnected U) (hV : IsPreconnected V)
    (hparts : W \ P = U ∪ V) :
    (U ⊆ interior K ∧ V ⊆ Kᶜ) ∨ (V ⊆ interior K ∧ U ⊆ Kᶜ) := by
  obtain ⟨e,he,hball⟩ := Metric.isOpen_iff.mp hW x hxW
  have hav (y : Plane) (hy : y ∈ U ∪ V) : y ∉ frontier K := by
    obtain ⟨hyW,hyP⟩ := hparts.ge hy
    exact fun hf => hyP (heq.le ⟨hf,hsmall hyW⟩).1
  apply local_two_sides hK hreg hx he hU hV
    (fun y hy => hav y (Or.inl hy)) (fun y hy => hav y (Or.inr hy))
  rintro y ⟨hy,hn⟩
  have hyW := hball hy
  exact hparts.le ⟨hyW,fun hp' => hn (heq.ge ⟨hp',hsmall hyW⟩).1⟩

/-- A pair of closed regions with the same local arc frontier has either
the same actual interior or opposite actual sides. This conclusion
requires no angular data. -/
theorem local_frontier_sides {K L P A : Set Plane} {p q x : Plane} {δ : ℝ}
    (hK : IsClosed K) (hL : IsClosed L)
    (hKr : closure (interior K) = K) (hLr : closure (interior L) = L)
    (hxK : x ∈ frontier K) (hxL : x ∈ frontier L)
    (hP : IsArcBetween P p q) (hA : IsArcBetween A q p)
    (hmeet : ∀ z ∈ P, z ∈ A → z = p ∨ z = q)
    (hx : x ∈ P) (hxp : x ≠ p) (hxq : x ≠ q) (hδ : 0 < δ)
    (heK : frontier K ∩ Metric.ball x δ = P ∩ Metric.ball x δ)
    (heL : frontier L ∩ Metric.ball x δ = P ∩ Metric.ball x δ) :
    ∃ e : ℝ, 0 < e ∧ e ≤ δ ∧
      ((interior K ∩ Metric.ball x e = interior L ∩ Metric.ball x e) ∨
       (interior K ∩ Metric.ball x e = Lᶜ ∩ Metric.ball x e)) := by
  obtain ⟨W,U,V,hW,hxW,hs,hU,hV,hparts⟩ :=
    relative_arc_chart hP hA hmeet hx hxp hxq hδ
  obtain ⟨e,he,hball⟩ := Metric.isOpen_iff.mp hW x hxW
  have hKe := chart_labels hK hKr hxK hW hxW hs heK hU hV hparts
  have hLe := chart_labels hL hLr hxL hW hxW hs heL hU hV hparts
  have part (M : Set Plane) (hM : IsClosed M)
      (heM : frontier M ∩ Metric.ball x δ = P ∩ Metric.ball x δ)
      (J N : Set Plane) (hJN : W \ P = J ∪ N)
      (hi : J ⊆ interior M) (ho : N ⊆ Mᶜ) :
      interior M ∩ Metric.ball x (min e δ) = J ∩ Metric.ball x (min e δ) ∧
        Mᶜ ∩ Metric.ball x (min e δ) = N ∩ Metric.ball x (min e δ) := by
    have hpart (y : Plane) (hy : y ∈ Metric.ball x (min e δ)) (hf : y ∉ frontier M) :
        y ∈ J ∪ N :=
      hJN.le ⟨hball (Metric.ball_subset_ball (min_le_left _ _) hy),
        fun hp' => hf (heM.ge ⟨hp',Metric.ball_subset_ball (min_le_right _ _) hy⟩).1⟩
    constructor
    · apply subset_antisymm
      · rintro y ⟨hy,hyb⟩
        exact ⟨(hpart y hyb (fun hf => hf.2 hy)).resolve_right
          (fun hn => ho hn (interior_subset hy)),hyb⟩
      · rintro y ⟨hy,hyb⟩
        exact ⟨hi hy,hyb⟩
    · apply subset_antisymm
      · rintro y ⟨hy,hyb⟩
        exact ⟨(hpart y hyb (fun hf => hy (hM.closure_eq.le (frontier_subset_closure hf)))).resolve_left
          (fun hj => hy (interior_subset (hi hj))),hyb⟩
      · rintro y ⟨hy,hyb⟩
        exact ⟨ho hy,hyb⟩
  have hrev : W \ P = V ∪ U := hparts.trans (union_comm _ _)
  refine ⟨min e δ,lt_min he hδ,min_le_right _ _,?_⟩
  rcases hKe with ⟨hKi,hKo⟩ | ⟨hKi,hKo⟩
  · have hK' := (part K hK heK U V hparts hKi hKo).1
    rcases hLe with ⟨hLi,hLo⟩ | ⟨hLi,hLo⟩
    · exact Or.inl (hK'.trans (part L hL heL U V hparts hLi hLo).1.symm)
    · exact Or.inr (hK'.trans (part L hL heL V U hrev hLi hLo).2.symm)
  · have hK' := (part K hK heK V U hrev hKi hKo).1
    rcases hLe with ⟨hLi,hLo⟩ | ⟨hLi,hLo⟩
    · exact Or.inr (hK'.trans (part L hL heL U V hparts hLi hLo).2.symm)
    · exact Or.inl (hK'.trans (part L hL heL V U hrev hLi hLo).1.symm)

end CurvedDudeney.Alpha
