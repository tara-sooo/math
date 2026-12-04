import CurvedDudeney.RoundTwo

set_option autoImplicit false
noncomputable section

namespace CurvedDudeney.Gamma
open Set
open scoped BigOperators

/-! R2 §5: work on the actual attachments of the certified graph. -/

theorem arc_carrier_compact (a : Arc) : IsCompact a.carrier :=
  isCompact_range a.continuous

theorem arc_carrier_nonempty (a : Arc) : a.carrier.Nonempty :=
  ⟨a.start, ⟨_, rfl⟩⟩

def incidentFlags {D : Three} (G : MaterialGraph D) (v : Fin G.vertexCount) :
    Finset (Fin G.edgeCount × Bool) :=
  Finset.univ.filter (fun f => G.endpoint f.1 f.2 = v)

def degree {D : Three} (G : MaterialGraph D) (v : Fin G.vertexCount) : ℕ :=
  (incidentFlags G v).card

theorem mem_incidentFlags {D : Three} (G : MaterialGraph D) (v : Fin G.vertexCount)
    (f : Fin G.edgeCount × Bool) :
    f ∈ incidentFlags G v ↔ G.endpoint f.1 f.2 = v := by
  simp [incidentFlags]

theorem exists_color_flag {D : Three} {I : Incidence D} {F : Skeleton I}
    {R : SimpleRay F} (C : Beta.CertifiedCore R) (v : Fin C.graph.vertexCount)
    (c : Placement) : ∃ f ∈ incidentFlags C.graph v, C.graph.color f.1 = c := by
  obtain ⟨p, hp⟩ := arc_carrier_nonempty (C.graph.arc v).arc
  rw [← C.material.twoPartitions v c] at hp
  obtain ⟨e,b,hc,hv,_⟩ := hp
  exact ⟨(e,b),(mem_incidentFlags _ _ _).mpr hv,hc⟩

theorem degree_ge_two {D : Three} {I : Incidence D} {F : Skeleton I}
    {R : SimpleRay F} (C : Beta.CertifiedCore R) (v : Fin C.graph.vertexCount) :
    2 ≤ degree C.graph v := by
  obtain ⟨f,hf,hfc⟩ := exists_color_flag C v .source
  obtain ⟨g,hg,hgc⟩ := exists_color_flag C v .target
  have hne : f ≠ g := by
    intro h
    rw [h,hgc] at hfc
    contradiction
  have hsub : ({f,g} : Finset _) ⊆ incidentFlags C.graph v := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact hf
    · exact hg
  have hcard := Finset.card_le_card hsub
  simpa [degree,hne] using hcard

theorem sum_degree {D : Three} (G : MaterialGraph D) :
    (∑ v : Fin G.vertexCount, degree G v) = 2 * G.edgeCount := by
  classical
  unfold degree incidentFlags
  rw [Finset.sum_card_fiberwise_eq_card_filter]
  simp [Fintype.card_prod, Nat.mul_comm]

theorem degree_excess {D : Three} {I : Incidence D} {F : Skeleton I}
    {R : SimpleRay F} (C : Beta.CertifiedCore R) :
    (∑ v : Fin C.graph.vertexCount, (degree C.graph v - 2)) = 2 := by
  have hsum : (∑ v : Fin C.graph.vertexCount, (degree C.graph v - 2)) +
      (∑ _v : Fin C.graph.vertexCount, (2 : ℕ)) =
      ∑ v : Fin C.graph.vertexCount, degree C.graph v := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro v _
    exact Nat.sub_add_cancel (degree_ge_two C v)
  have hr := C.toRecurrentCore.rank
  change C.graph.edgeCount = C.graph.vertexCount + 1 at hr
  rw [sum_degree,hr] at hsum
  simp at hsum
  omega

theorem degree_le_four {D : Three} {I : Incidence D} {F : Skeleton I}
    {R : SimpleRay F} (C : Beta.CertifiedCore R) (v : Fin C.graph.vertexCount) :
    degree C.graph v ≤ 4 := by
  have h := Finset.single_le_sum
    (f := fun w : Fin C.graph.vertexCount => degree C.graph w - 2)
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ v)
  rw [degree_excess C] at h
  omega

/-- At a degree-two vertex, each color has one incident attachment,
and that attachment is the entire original material arc. -/
theorem degree_two_whole {D : Three} {I : Incidence D} {F : Skeleton I}
    {R : SimpleRay F} (C : Beta.CertifiedCore R) (e : Fin C.graph.edgeCount)
    (b : Bool) (hdeg : degree C.graph (C.graph.endpoint e b) = 2) :
    (C.graph.attachment e b).carrier =
      (C.graph.arc (C.graph.endpoint e b)).arc.carrier := by
  let v := C.graph.endpoint e b
  let f : Fin C.graph.edgeCount × Bool := (e,b)
  have hf : f ∈ incidentFlags C.graph v := (mem_incidentFlags _ _ _).mpr rfl
  obtain ⟨g,hg,hgc⟩ := exists_color_flag C v (C.graph.color e).other
  have hcolor : C.graph.color e ≠ C.graph.color g.1 := by
    rw [hgc]
    cases C.graph.color e <;> decide
  have hne : f ≠ g := by
    intro he
    apply hcolor
    exact congrArg (fun z : Fin C.graph.edgeCount × Bool => C.graph.color z.1) he
  have hsub : ({f,g} : Finset _) ⊆ incidentFlags C.graph v := by
    intro z hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl
    · exact hf
    · exact hg
  have hcard : (incidentFlags C.graph v).card ≤ ({f,g} : Finset _).card := by
    change degree C.graph v ≤ _
    rw [hdeg]
    simp [hne]
  have heq := Finset.eq_of_subset_of_card_le hsub hcard
  apply Subset.antisymm (C.graph.attachmentContained e b)
  intro x hx
  change x ∈ (C.graph.arc v).arc.carrier at hx
  rw [← C.material.twoPartitions v (C.graph.color e)] at hx
  obtain ⟨k,d,hkc,hkv,hx⟩ := hx
  have hkd : (k,d) ∈ incidentFlags C.graph v := (mem_incidentFlags _ _ _).mpr hkv
  rw [← heq] at hkd
  simp only [Finset.mem_insert, Finset.mem_singleton] at hkd
  rcases hkd with he | he
  · have hek : k = e := congrArg Prod.fst he
    have hed : d = b := congrArg Prod.snd he
    simpa [hek,hed] using hx
  · exact (hcolor (hkc.symm.trans (congrArg (fun z : Fin C.graph.edgeCount × Bool =>
      C.graph.color z.1) he))).elim

theorem wholeStep_of_degree_two {D : Three} {I : Incidence D} {F : Skeleton I}
    {R : SimpleRay F} (C : Beta.CertifiedCore R) {v w : Fin C.graph.vertexCount}
    (h : C.graph.Adjacent v w) (hw : degree C.graph w = 2) :
    WholeStep C.graph v w := by
  obtain ⟨e,b,hv,he⟩ := h
  cases b with
  | false =>
    left
    refine ⟨e,hv,he,?_⟩
    rw [← he]
    exact degree_two_whole C e true (he.symm ▸ hw)
  | true =>
    right
    refine ⟨e,hv,he,?_⟩
    rw [← he]
    exact degree_two_whole C e false (he.symm ▸ hw)

/-- Tail transitions are the original oriented edges, not a freely
chosen abstract return map. -/
theorem actual_link_tail {D : Three} {I : Incidence D} {F : Skeleton I}
    {R : SimpleRay F} (C : Beta.CertifiedCore R) :
    ∃ N : ℕ, ∀ n ≥ N, ∃ e : OrientedEdge C.graph,
      ActualLink C.graph e (R.visit n) (R.visit (n+1)) ∧
      (R.visit n).atPoint.point ∈ Beta.arcOpen (C.graph.attachment e.1 e.2) ∧
      (R.visit (n+1)).atPoint.point ∈ Beta.arcOpen (C.graph.attachment e.1 (!e.2)) := by
  obtain ⟨N,hN⟩ := C.material.actualRaySteps
  refine ⟨N,?_⟩
  intro n hn
  obtain ⟨e,b,hc,hs,ht,hp,hq,hm⟩ := hN n hn
  refine ⟨(e,b),⟨hc.symm,hs,ht,hp.1,hq.1,?_⟩,hp,hq⟩
  cases b with
  | false => exact hm.symm
  | true =>
    change (R.visit (n+1)).atPoint.point =
      (C.graph.transport e).symm (R.visit n).atPoint.point
    exact (C.graph.transport e).injective (by simpa using hm)

theorem actual_word_exists {D : Three} {I : Incidence D} {F : Skeleton I}
    {R : SimpleRay F} (C : Beta.CertifiedCore R) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ k : ℕ, ∃ es : List (OrientedEdge C.graph),
      es.length = k ∧ ActualWord C.toRecurrentCore n es := by
  obtain ⟨N,hN⟩ := actual_link_tail C
  refine ⟨N,?_⟩
  intro n hn k
  induction k generalizing n with
  | zero => exact ⟨[],rfl,trivial⟩
  | succ k ih =>
    obtain ⟨e,he,_,_⟩ := hN n hn
    obtain ⟨es,hlen,hw⟩ := ih (n+1) (by omega)
    exact ⟨e::es,by simp [hlen],⟨he,hw⟩⟩

theorem ray_phase_even {D : Three} {I : Incidence D} {F : Skeleton I}
    (R : SimpleRay F) (n k : ℕ) :
    (R.visit (n+k)).next =
      if k % 2 = 0 then (R.visit n).next else (R.visit n).next.other := by
  induction k with
  | zero => simp
  | succ k ih =>
    have he : n+(k+1) = (n+k)+1 := by omega
    rw [he,R.flip,ih]
    by_cases hk : k % 2 = 0
    · have hne : (k+1) % 2 ≠ 0 := by omega
      simp [hk,hne]
    · have hz : (k+1) % 2 = 0 := by omega
      simp only [hk,hz,if_false,if_true]
      cases (R.visit n).next <;> rfl

theorem actual_return_length_even {D : Three} {I : Incidence D} {F : Skeleton I}
    (R : SimpleRay F) (n k : ℕ) (h : (R.visit (n+k)).next = (R.visit n).next) :
    k % 2 = 0 := by
  rw [ray_phase_even] at h
  by_contra hn
  simp only [hn,if_false] at h
  cases (R.visit n).next <;> contradiction

theorem ordered_return_words_even {D : Three} {I : Incidence D} {F : Skeleton I}
    {R : SimpleRay F} {C : Beta.CertifiedCore R} (W : OrderedRootReturn C)
    (n : ℕ) :
    ∃ b, W.rootReturn.exchange.orbit n ∈ (W.rootReturn.exchange.domain b).carrier ∧
      (W.rootReturn.words b).length % 2 = 0 ∧
      ActualWord C.toRecurrentCore (W.rootReturn.time n) (W.rootReturn.words b) := by
  obtain ⟨b,hb,ht,hw⟩ := W.rootReturn.actualWords n
  refine ⟨b,hb,actual_return_length_even R _ _ ?_,hw⟩
  rw [← ht,W.phaseActual,W.phaseActual]

/-! Compact arc stabilizers and ordered partitions. -/

def arcChart (a : Arc) : ArcParam ≃ₜ a.carrier := by
  let e := Equiv.ofInjective a.point a.injective
  have hc : Continuous e := a.continuous.subtype_mk _
  exact e.toHomeomorphOfContinuousClosed hc hc.isClosedMap

theorem arcChart_val (a : Arc) (t : ArcParam) :
    ((arcChart a t : a.carrier) : Plane) = a.point t := rfl

/-- An isometric self-map of a compact Jordan arc has order at most
two on that arc; no rectifiability or orientation hypothesis. -/
theorem arc_self_isometry_square (a : Arc) (f : Plane ≃ᵢ Plane)
    (hf : f '' a.carrier = a.carrier) :
    ∀ x ∈ a.carrier, f (f x) = x := by
  let h := arcChart a
  have hm (t : ArcParam) : f (a.point t) ∈ a.carrier := by
    rw [← hf]
    exact ⟨a.point t,⟨t,rfl⟩,rfl⟩
  let u : ArcParam → ArcParam := fun t => h.symm ⟨f (a.point t), hm t⟩
  have hu (t : ArcParam) : a.point (u t) = f (a.point t) := by
    exact congrArg Subtype.val (h.apply_symm_apply ⟨f (a.point t),hm t⟩)
  have hui : Function.Injective u := by
    intro s t he
    exact a.injective (f.injective ((hu s).symm.trans ((congrArg a.point he).trans (hu t))))
  have hus : Function.Surjective u := by
    intro t
    have ht : a.point t ∈ a.carrier := ⟨t,rfl⟩
    rw [← hf] at ht
    obtain ⟨_,⟨s,rfl⟩,hs⟩ := ht
    exact ⟨s,a.injective ((hu s).trans hs)⟩
  have huc : Continuous u :=
    h.symm.continuous.comp ((f.continuous.comp a.continuous).subtype_mk _)
  let g : ArcParam ≃ ArcParam := Equiv.ofBijective u ⟨hui,hus⟩
  have hmono : StrictMono (fun t => u (u t)) := by
    rcases huc.strictMono_of_inj_boundedOrder' hui with hinc | hdec
    · intro s t hst
      exact hinc (hinc hst)
    · intro s t hst
      exact hdec (hdec hst)
  let g2 : ArcParam ≃o ArcParam :=
    { toEquiv := g.trans g
      map_rel_iff' := hmono.le_iff_le }
  have hfix := increasing_arc_isometry_fixed a (f.trans f) g2 (by
    intro t
    change f (f (a.point t)) = a.point (u (u t))
    rw [hu,hu])
  exact hfix

def arcSuffix (a : Arc) (p : ArcParam) : Set Plane :=
  a.point '' Set.Ici p

theorem orderedSplit_carrier (a : Arc) (parts : Bool → Arc) (S : OrderedSplit a parts)
    (b : Bool) : (parts b).carrier =
      if b then arcSuffix a S.cut else arcPrefix a S.cut := by
  have h : (parts b).carrier = a.point '' Set.range (S.parameter b) := by
    ext x
    constructor
    · rintro ⟨t,rfl⟩
      exact ⟨S.parameter b t,⟨t,rfl⟩,(S.actual b t).symm⟩
    · rintro ⟨_,⟨t,rfl⟩,rfl⟩
      exact ⟨t,S.actual b t⟩
  rw [h,S.rangeExact]
  cases b <;> rfl

theorem prefix_suffix_inter (a : Arc) (p : ArcParam) :
    arcPrefix a p ∩ arcSuffix a p = {a.point p} := by
  ext x
  constructor
  · rintro ⟨⟨s,hs,rfl⟩,t,ht,he⟩
    have hst : t = s := a.injective he
    subst t
    have hsp : s = p := le_antisymm hs ht
    simp [hsp]
  · intro hx
    have he : x = a.point p := by simpa using hx
    subst x
    exact ⟨⟨p,le_rfl,rfl⟩,⟨p,le_rfl,rfl⟩⟩

theorem same_order_cuts_eq {D : Three} {I : Incidence D} {F : Skeleton I}
    {R : SimpleRay F} {C : Beta.CertifiedCore R} (W : OrderedRootReturn C)
    (h : W.domainIndex = W.rangeIndex) :
    W.domainOrder.cut = W.rangeOrder.cut := by
  let E := W.rootReturn.exchange
  have hd := orderedSplit_carrier E.whole _ W.domainOrder false
  have hr := orderedSplit_carrier E.whole _ W.rangeOrder false
  change (E.domain (W.domainIndex false)).carrier = arcPrefix E.whole W.domainOrder.cut at hd
  change (E.range (W.rangeIndex false)).carrier = arcPrefix E.whole W.rangeOrder.cut at hr
  have him := E.imageEq (W.domainIndex false)
  rw [hd,h] at him
  rw [hr] at him
  exact prefix_eq_of_isometry E.whole _ _ _ him

theorem same_order_branch_self {D : Three} {I : Incidence D} {F : Skeleton I}
    {R : SimpleRay F} {C : Beta.CertifiedCore R} (W : OrderedRootReturn C)
    (h : W.domainIndex = W.rangeIndex) (b : Bool) :
    W.rootReturn.exchange.branchMap b '' (W.rootReturn.exchange.domain b).carrier =
      (W.rootReturn.exchange.domain b).carrier := by
  let E := W.rootReturn.exchange
  obtain ⟨j,rfl⟩ := W.domainIndex.surjective b
  have hd := orderedSplit_carrier E.whole _ W.domainOrder j
  have hr := orderedSplit_carrier E.whole _ W.rangeOrder j
  have hcut := same_order_cuts_eq W h
  rw [E.imageEq]
  change (E.range (W.domainIndex j)).carrier = (E.domain (W.domainIndex j)).carrier
  have hd' : (E.domain (W.domainIndex j)).carrier =
      if j then arcSuffix E.whole W.domainOrder.cut else arcPrefix E.whole W.domainOrder.cut := hd
  have hr' : (E.range (W.rangeIndex j)).carrier =
      if j then arcSuffix E.whole W.rangeOrder.cut else arcPrefix E.whole W.rangeOrder.cut := hr
  rw [← h] at hr'
  rw [hd',hr',hcut]

theorem ordered_domain_inter {D : Three} {I : Incidence D} {F : Skeleton I}
    {R : SimpleRay F} {C : Beta.CertifiedCore R} (W : OrderedRootReturn C)
    {b d : Bool} (hne : b ≠ d) :
    (W.rootReturn.exchange.domain b).carrier ∩ (W.rootReturn.exchange.domain d).carrier =
      {W.rootReturn.exchange.whole.point W.domainOrder.cut} := by
  let E := W.rootReturn.exchange
  obtain ⟨i,rfl⟩ := W.domainIndex.surjective b
  obtain ⟨j,rfl⟩ := W.domainIndex.surjective d
  have hij : i ≠ j := fun he => hne (congrArg W.domainIndex he)
  have hi := orderedSplit_carrier E.whole _ W.domainOrder i
  have hj := orderedSplit_carrier E.whole _ W.domainOrder j
  change (E.domain (W.domainIndex i)).carrier = _ at hi
  change (E.domain (W.domainIndex j)).carrier = _ at hj
  change (E.domain (W.domainIndex i)).carrier ∩ (E.domain (W.domainIndex j)).carrier = _
  rw [hi,hj]
  cases i <;> cases j
  · contradiction
  · exact prefix_suffix_inter _ _
  · rw [Set.inter_comm]
    exact prefix_suffix_inter _ _
  · contradiction

/-- In unchanged order both branch maps preserve their compact arcs.
The simple ray cannot execute even two consecutive steps away from the
single shared cut. Thus the actual interval partition is swapped. -/
theorem ordered_return_swapped {D : Three} {I : Incidence D} {F : Skeleton I}
    {R : SimpleRay F} {C : Beta.CertifiedCore R} (W : OrderedRootReturn C) :
    W.domainIndex ≠ W.rangeIndex := by
  intro h
  let E := W.rootReturn.exchange
  let z := E.whole.point W.domainOrder.cut
  have hn : ∃ n : ℕ, E.orbit (n+1) ≠ z := by
    by_cases he : E.orbit 1 = z
    · exact ⟨1,fun he' => (by decide : (1 : ℕ) ≠ 2)
        (E.simple (he.trans he'.symm))⟩
    · exact ⟨0,he⟩
  obtain ⟨n,hn⟩ := hn
  obtain ⟨b,hb,hs⟩ := E.step n
  obtain ⟨d,hd,ht⟩ := E.step (n+1)
  have him := same_order_branch_self W h b
  have hp : E.orbit (n+1) ∈ (E.domain b).carrier := by
    rw [← him,hs]
    exact ⟨E.orbit n,hb,rfl⟩
  have hbd : b = d := by
    by_contra hne
    have hm : E.orbit (n+1) ∈ (E.domain b).carrier ∩ (E.domain d).carrier := ⟨hp,hd⟩
    rw [ordered_domain_inter W hne] at hm
    exact hn hm
  subst d
  have hperiod := arc_self_isometry_square (E.domain b) (E.branchMap b) him (E.orbit n) hb
  rw [hs,hperiod] at ht
  exact (by omega : n+1+1 ≠ n) (E.simple ht)

/-! Terminal numerical and actual cut geometry. -/

theorem exact_internal_gap_count {D : Three} {I : Incidence D} {F : Skeleton I}
    {R : SimpleRay F} (C : Beta.CertifiedCore R) : C.circuits.internalCount = 2 := by
  rw [← C.countsMatch]
  exact (Beta.rank_count _ _ _ _ _ _ C.counts.positive C.counts.degreeIdentity
    C.counts.portIdentity C.counts.incidenceInjection C.counts.markedBound C.counts.excludeFour).1

theorem internal_gap_actual_mark {D : Three} {I : Incidence D} {F : Skeleton I}
    {R : SimpleRay F} (C : Beta.CertifiedCore R) (J : IncidenceGeometry I)
    (G : CoreGeometry C) (f : Beta.EndpointFlag C.graph)
    (hf : f ∈ C.circuits.gapRepresentative)
    (hc : C.graph.color f.1 = C.graph.color (C.circuits.gapMate f).1) :
    ActualMark D (G.gapCharge f).1 (physical (G.gapCharge f).1 (G.gapCharge f).2) :=
  (J.markExact _ _).mp (G.gapChargeMarked f hf hc)

theorem internal_gap_two_distinct_charges {D : Three} {I : Incidence D} {F : Skeleton I}
    {R : SimpleRay F} (C : Beta.CertifiedCore R) (G : CoreGeometry C) :
    ∃ f g : Beta.EndpointFlag C.graph,
      f ∈ C.circuits.gapRepresentative ∧ g ∈ C.circuits.gapRepresentative ∧
      C.graph.color f.1 = C.graph.color (C.circuits.gapMate f).1 ∧
      C.graph.color g.1 = C.graph.color (C.circuits.gapMate g).1 ∧
      G.gapCharge f ≠ G.gapCharge g := by
  classical
  let A := C.circuits.gapRepresentative.filter
    (fun f => C.graph.color f.1 = C.graph.color (C.circuits.gapMate f).1)
  have ha : A.card = 2 := exact_internal_gap_count C
  obtain ⟨f,hf,g,hg,hne⟩ := Finset.one_lt_card.mp (by omega : 1 < A.card)
  have hff := Finset.mem_filter.mp hf
  have hgg := Finset.mem_filter.mp hg
  exact ⟨f,g,hff.1,hgg.1,hff.2,hgg.2,fun he =>
    hne (G.gapChargeInjective f g hff.1 hgg.1 hff.2 hgg.2 he)⟩

theorem side_gt_two_div_height : 2 / Real.sqrt 3 < equalAreaSide := by
  have hh : 0 < Real.sqrt 3 := Real.sqrt_pos.2 (by norm_num)
  have hsq : Real.sqrt 3 * Real.sqrt 3 = 3 := by
    nlinarith only [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
  have ha : 0 < equalAreaSide := Eta.s_pos
  have hasq : equalAreaSide * equalAreaSide = Real.sqrt 3 := by
    simpa [pow_two,Eta.h] using Eta.s_sq
  have hgt : (4:ℝ)/3 < Real.sqrt 3 := by
    nlinarith only [hsq,hh]
  have hs : (equalAreaSide * Real.sqrt 3)^2 = 3 * Real.sqrt 3 := by
    rw [mul_pow,pow_two equalAreaSide,hasq,pow_two (Real.sqrt 3),hsq]
    ring
  have hp : 0 < equalAreaSide * Real.sqrt 3 := mul_pos ha hh
  apply (div_lt_iff₀ hh).2
  nlinarith only [hs,hgt,hp]

/-- Base and left-side inward unit-normal segments in the audited
triangle coordinates. Their upper endpoints alone give all four
bounds used in the R2 crossing computation. -/
def baseNormal (x u : ℝ) : Plane := Eta.point x u

def leftNormal (t v : ℝ) : Plane :=
  Eta.point (t/2+v*(Real.sqrt 3/2)) (Real.sqrt 3*t/2-v/2)

theorem actual_normal_bounds (x t : ℝ)
    (hx : baseNormal x equalAreaSide ∈ triangle)
    (ht : leftNormal t equalAreaSide ∈ triangle) :
    equalAreaSide / Real.sqrt 3 ≤ x ∧ x ≤ 2-equalAreaSide/Real.sqrt 3 ∧
    equalAreaSide / Real.sqrt 3 ≤ t ∧ t ≤ 2-equalAreaSide/Real.sqrt 3 := by
  let h := Real.sqrt 3
  have hh : 0 < h := Real.sqrt_pos.2 (by norm_num)
  have hsq : h*h=3 := by dsimp [h]; nlinarith only [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
  change 0 ≤ equalAreaSide ∧ equalAreaSide ≤ h*x ∧ equalAreaSide ≤ h*(2-x) at hx
  change 0 ≤ h*t/2-equalAreaSide/2 ∧
    h*t/2-equalAreaSide/2 ≤ h*(t/2+equalAreaSide*(h/2)) ∧
    h*t/2-equalAreaSide/2 ≤ h*(2-(t/2+equalAreaSide*(h/2))) at ht
  have hmul : h*(equalAreaSide*(h/2))=3*equalAreaSide/2 := by
    calc
      _ = (h*h)*equalAreaSide/2 := by ring
      _ = _ := by rw [hsq]
  have hxlo := (div_le_iff₀ hh).2 (by linarith only [hx.2.1])
  have hxhi : x ≤ 2-equalAreaSide/h := by
    have hx' : equalAreaSide/h ≤ 2-x := (div_le_iff₀ hh).2 (by nlinarith only [hx.2.2])
    linarith
  have htlo := (div_le_iff₀ hh).2 (by linarith only [ht.1])
  have hthi : t ≤ 2-equalAreaSide/h := by
    have ht' : equalAreaSide/h ≤ 2-t := (div_le_iff₀ hh).2 (by
      nlinarith only [ht.2.2,hmul])
    linarith
  exact ⟨hxlo,hxhi,htlo,hthi⟩

theorem actual_normal_crossing (x t : ℝ)
    (hx : baseNormal x equalAreaSide ∈ triangle)
    (ht : leftNormal t equalAreaSide ∈ triangle) :
    ∃ u v : ℝ, 0 < u ∧ u < equalAreaSide ∧ 0 < v ∧ v < equalAreaSide ∧
      baseNormal x u = leftNormal t v := by
  let h := Real.sqrt 3
  have hh : 0 < h := Real.sqrt_pos.2 (by norm_num)
  have hsq : h*h=3 := by dsimp [h]; nlinarith only [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
  obtain ⟨hxlo,hxhi,htlo,hthi⟩ := actual_normal_bounds x t hx ht
  obtain ⟨hu,hu',hv,hv'⟩ := perpendicular_parameters h equalAreaSide x t hh hsq
    side_gt_two_div_height hxlo hxhi htlo hthi
  obtain ⟨h0,h1⟩ := perpendicular_coordinate_meeting h x t hh hsq
  refine ⟨(2*t-x)/h,(2*x-t)/h,hu,hu',hv,hv',?_⟩
  ext i
  fin_cases i
  · exact h0
  · exact h1

/-- For two seams assigned to the two actual source cuts, the
intersection is impossible. The second segment is asserted to lie
in the open second cut, not merely on an abstract graph edge. -/
theorem actual_distinct_cut_normals_impossible {D : Three} (I : Incidence D)
    (x t : ℝ) (hx : baseNormal x equalAreaSide ∈ triangle)
    (ht : leftNormal t equalAreaSide ∈ triangle)
    (hfirst : ∀ u, 0 < u → u < equalAreaSide →
      baseNormal x u ∈ I.source.first.cut.arc.carrier)
    (hsecond : ∀ v, 0 < v → v < equalAreaSide →
      leftNormal t v ∈ Beta.arcOpen I.source.second.cut.arc) : False := by
  obtain ⟨u,v,hu,hu',hv,hv',he⟩ := actual_normal_crossing x t hx ht
  exact Set.disjoint_left.mp
    (actual_two_cut_interiors_disjoint Alpha.jordanPieceTopology I.source)
    (hfirst u hu hu') (he.symm ▸ hsecond v hv hv')

end CurvedDudeney.Gamma
