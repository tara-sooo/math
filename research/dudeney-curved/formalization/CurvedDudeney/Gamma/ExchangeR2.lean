import CurvedDudeney.Gamma.RoundTwoImpl

set_option autoImplicit false
noncomputable section
namespace CurvedDudeney.Gamma
open Set

/-! Translation-only returns cannot support the actual nonlinear core. -/

theorem exchange_orbit_mem (E : Exchange) (n : ℕ) :
    E.orbit n ∈ E.whole.carrier := by
  have h : closure (Set.range E.orbit) = E.whole.carrier := by
    simpa using E.denseTails 0
  rw [← h]
  exact subset_closure ⟨n,rfl⟩

theorem translation_orbit_counts (E : Exchange) (u v : Plane)
    (hu : ∀ p i, E.branchMap false p i = p i + u i)
    (hv : ∀ p i, E.branchMap true p i = p i + v i) (n : ℕ) :
    ∃ k l : ℕ, k+l=n ∧ ∀ i : Fin 2,
      E.orbit n i = E.orbit 0 i + (k:ℝ)*u i + (l:ℝ)*v i := by
  induction n with
  | zero => exact ⟨0,0,rfl,by simp⟩
  | succ n ih =>
    obtain ⟨k,l,hkl,hc⟩ := ih
    obtain ⟨b,_,hs⟩ := E.step n
    cases b
    · refine ⟨k+1,l,by omega,?_⟩
      intro i
      rw [hs,hu,hc]
      push_cast
      ring
    · refine ⟨k,l+1,by omega,?_⟩
      intro i
      rw [hs,hv,hc]
      push_cast
      ring

def crossDet (u v : Plane) : ℝ := u 0*v 1-u 1*v 0

def lineThrough (o d : Plane) : Set Plane :=
  {p | (p 0-o 0)*d 1-(p 1-o 1)*d 0=0}

theorem lineThrough_closed (o d : Plane) : IsClosed (lineThrough o d) := by
  unfold lineThrough
  apply isClosed_eq _ continuous_const
  fun_prop

theorem translation_vectors_dependent (E : Exchange) (u v : Plane)
    (hu : ∀ p i, E.branchMap false p i = p i + u i)
    (hv : ∀ p i, E.branchMap true p i = p i + v i) :
    crossDet u v = 0 := by
  by_contra hne
  let L : Plane → ℝ := fun p =>
    ((v 1-u 1)*(p 0-E.orbit 0 0)+(u 0-v 0)*(p 1-E.orbit 0 1))/crossDet u v
  have hcont : Continuous L := by unfold L; fun_prop
  obtain ⟨M,hM⟩ := ((arc_carrier_compact E.whole).image hcont).bddAbove
  have hL (n : ℕ) : L (E.orbit n) = n := by
    obtain ⟨k,l,hkl,hc⟩ := translation_orbit_counts E u v hu hv n
    have hkn : (k:ℝ)+(l:ℝ)=n := by exact_mod_cast hkl
    calc
      L (E.orbit n) = ((k:ℝ)+(l:ℝ))*crossDet u v/crossDet u v := by
        dsimp [L,crossDet]
        rw [hc 0,hc 1]
        ring
      _ = n := by rw [mul_div_cancel_right₀ _ hne,hkn]
  obtain ⟨n,hn⟩ := exists_nat_gt M
  have hle := hM (show L (E.orbit n) ∈ L '' E.whole.carrier from
    ⟨E.orbit n,exchange_orbit_mem E n,rfl⟩)
  rw [hL] at hle
  exact (not_lt_of_ge hle) hn

theorem translation_orbit_line (E : Exchange) (u v : Plane)
    (hu : ∀ p i, E.branchMap false p i = p i + u i)
    (hv : ∀ p i, E.branchMap true p i = p i + v i) :
    ∃ d : Plane, d ≠ 0 ∧ E.whole.carrier ⊆ lineThrough (E.orbit 0) d := by
  have hdet := translation_vectors_dependent E u v hu hv
  have hdense : closure (Set.range E.orbit) = E.whole.carrier := by
    simpa using E.denseTails 0
  by_cases hzero : u=0
  · have hvne : v ≠ 0 := by
      intro hz
      obtain ⟨b,_,hs⟩ := E.step 0
      have he : E.orbit 1 = E.orbit 0 := by
        ext i
        change E.orbit 1 i = E.orbit 0 i
        cases b
        · rw [hs,hu,hzero]; simp
        · rw [hs,hv,hz]; simp
      exact (by decide : (1:ℕ) ≠ 0) (E.simple he)
    refine ⟨v,hvne,?_⟩
    rw [← hdense]
    apply closure_minimal _ (lineThrough_closed _ _)
    rintro _ ⟨n,rfl⟩
    obtain ⟨k,l,_,hc⟩ := translation_orbit_counts E u v hu hv n
    change (E.orbit n 0-E.orbit 0 0)*v 1-(E.orbit n 1-E.orbit 0 1)*v 0=0
    rw [hc 0,hc 1,hzero]
    simp
    ring
  · refine ⟨u,hzero,?_⟩
    rw [← hdense]
    apply closure_minimal _ (lineThrough_closed _ _)
    rintro _ ⟨n,rfl⟩
    obtain ⟨k,l,_,hc⟩ := translation_orbit_counts E u v hu hv n
    change (E.orbit n 0-E.orbit 0 0)*u 1-(E.orbit n 1-E.orbit 0 1)*u 0=0
    rw [hc 0,hc 1]
    change u 0*v 1-u 1*v 0=0 at hdet
    calc
      _ = -(l:ℝ)*(u 0*v 1-u 1*v 0) := by ring
      _ = 0 := by rw [hdet,mul_zero]

theorem line_coordinate_injective (o d : Plane) (j : Fin 2) (hj : d j ≠ 0)
    {p q : Plane} (hp : p ∈ lineThrough o d) (hq : q ∈ lineThrough o d)
    (he : p j=q j) : p=q := by
  change (p 0-o 0)*d 1-(p 1-o 1)*d 0=0 at hp
  change (q 0-o 0)*d 1-(q 1-o 1)*d 0=0 at hq
  fin_cases j
  · change p 0=q 0 at he
    change d 0 ≠ 0 at hj
    rw [he] at hp
    have h : (p 1-q 1)*d 0=0 := by nlinarith only [hp,hq]
    have h1 := sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_right hj)
    ext i
    fin_cases i
    · exact he
    · exact h1
  · change p 1=q 1 at he
    change d 1 ≠ 0 at hj
    rw [he] at hp
    have h : (p 0-q 0)*d 1=0 := by nlinarith only [hp,hq]
    have h0 := sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_right hj)
    ext i
    fin_cases i
    · exact h0
    · exact he

theorem exists_nonzero_coordinate (d : Plane) (hd : d ≠ 0) :
    ∃ j : Fin 2, d j ≠ 0 := by
  by_contra! h
  apply hd
  ext i
  exact h i

theorem line_combination (o d x y : Plane) (hx : x ∈ lineThrough o d)
    (hy : y ∈ lineThrough o d) (r : ℝ) :
    (1-r) • x+r • y ∈ lineThrough o d := by
  change (x 0-o 0)*d 1-(x 1-o 1)*d 0=0 at hx
  change (y 0-o 0)*d 1-(y 1-o 1)*d 0=0 at hy
  unfold lineThrough
  simp only [Set.mem_setOf_eq,PiLp.add_apply,PiLp.smul_apply,smul_eq_mul]
  linear_combination (1-r)*hx+r*hy

theorem arc_contains_segment_of_line (a : Arc) (o d : Plane) (hd : d ≠ 0)
    (hline : a.carrier ⊆ lineThrough o d) :
    segment ℝ a.start a.finish ⊆ a.carrier := by
  obtain ⟨j,hj⟩ := exists_nonzero_coordinate d hd
  let g : ArcParam → ℝ := fun t => a.point t j
  have hc : Continuous (fun p : Plane => p j) :=
    PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) j
  have hg : Continuous g := hc.comp a.continuous
  have hs : a.start ∈ a.carrier := ⟨_,rfl⟩
  have ht : a.finish ∈ a.carrier := ⟨_,rfl⟩
  let z : ArcParam := ⟨0,by constructor <;> norm_num⟩
  let w : ArcParam := ⟨1,by constructor <;> norm_num⟩
  have hz : g z = a.start j := rfl
  have hw : g w = a.finish j := rfl
  rw [segment_eq_image]
  rintro _ ⟨r,hr,rfl⟩
  let p : Plane := (1-r) • a.start+r • a.finish
  have hp := line_combination o d a.start a.finish (hline hs) (hline ht) r
  have hpj : p j = (1-r)*a.start j+r*a.finish j := by
    simp [p,PiLp.add_apply,PiLp.smul_apply,smul_eq_mul]
  have hmem : p j ∈ Set.range g := by
    rcases le_total (a.start j) (a.finish j) with h | h
    · apply intermediate_value_univ z w hg
      rw [hz,hw,hpj]
      constructor
      · nlinarith only [mul_nonneg hr.1 (sub_nonneg.mpr h)]
      · nlinarith only [mul_nonneg (sub_nonneg.mpr hr.2) (sub_nonneg.mpr h)]
    · apply intermediate_value_univ w z hg
      rw [hz,hw,hpj]
      constructor
      · nlinarith only [mul_nonneg (sub_nonneg.mpr hr.2) (sub_nonneg.mpr h)]
      · nlinarith only [mul_nonneg hr.1 (sub_nonneg.mpr h)]
  obtain ⟨t,htj⟩ := hmem
  have hm : a.point t ∈ a.carrier := ⟨t,rfl⟩
  have he := line_coordinate_injective o d j hj (hline hm) hp htj
  change p ∈ a.carrier
  exact ⟨t,he⟩

def straightArc (x y : Plane) (hne : x ≠ y) : Arc where
  point := fun t => (1-(t:ℝ)) • x+(t:ℝ) • y
  continuous := by fun_prop
  injective := by
    intro s t he
    apply Subtype.ext
    have hj : ∃ j : Fin 2, x j ≠ y j := by
      by_contra! h
      apply hne
      ext i
      exact h i
    obtain ⟨j,hj⟩ := hj
    have hh := congrArg (fun p : Plane => p j) he
    simp only [PiLp.add_apply,PiLp.smul_apply,smul_eq_mul] at hh
    have h : ((s:ℝ)-(t:ℝ))*(x j-y j)=0 := by nlinarith only [hh]
    exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_right (sub_ne_zero.mpr hj))

theorem straightArc_start (x y : Plane) (hne : x ≠ y) :
    (straightArc x y hne).start=x := by
  change (1-(0:ℝ)) • x+(0:ℝ) • y=x
  simp

theorem straightArc_finish (x y : Plane) (hne : x ≠ y) :
    (straightArc x y hne).finish=y := by
  change (1-(1:ℝ)) • x+(1:ℝ) • y=y
  simp

theorem straightArc_carrier (x y : Plane) (hne : x ≠ y) :
    (straightArc x y hne).carrier = segment ℝ x y := by
  rw [segment_eq_image]
  ext z
  constructor
  · rintro ⟨t,rfl⟩
    exact ⟨t,t.property,rfl⟩
  · rintro ⟨t,ht,rfl⟩
    exact ⟨⟨t,ht⟩,rfl⟩

theorem straightArc_straight (x y : Plane) (hne : x ≠ y) :
    (straightArc x y hne).IsStraight := by
  unfold Arc.IsStraight
  rw [straightArc_carrier,straightArc_start,straightArc_finish]

/-- Both translation branches contradict the certified absence of any
straight subarc of the very same root material arc. -/
theorem ordered_return_not_two_translations {D : Three} {I : Incidence D}
    {F : Skeleton I} {R : SimpleRay F} {C : Beta.CertifiedCore R}
    (W : OrderedRootReturn C) (u v : Plane)
    (hu : ∀ p i, W.rootReturn.exchange.branchMap false p i = p i+u i)
    (hv : ∀ p i, W.rootReturn.exchange.branchMap true p i = p i+v i) : False := by
  let a := W.rootReturn.exchange.whole
  obtain ⟨d,hd,hline⟩ := translation_orbit_line W.rootReturn.exchange u v hu hv
  have hsub := arc_contains_segment_of_line a _ d hd hline
  let z := straightArc a.start a.finish (Alpha.arc_start_ne_finish a)
  have hz : z.carrier ⊆ a.carrier := by
    rw [straightArc_carrier]
    exact hsub
  have hroot : z.carrier ⊆ (C.graph.arc W.rootReturn.root).arc.carrier := by
    change z.carrier ⊆ (C.toRecurrentCore.graph.arc W.rootReturn.root).arc.carrier
    rw [← W.rootReturn.wholeEq]
    exact hz
  let b : IntrinsicArc D :=
    ⟨(C.graph.arc W.rootReturn.root).owner,z,
      hroot.trans (C.graph.arc W.rootReturn.root).boundary⟩
  exact C.material.noLinearSubarc W.rootReturn.root b rfl hroot
    (straightArc_straight a.start a.finish (Alpha.arc_start_ne_finish a))

/-! Ordered endpoint identities of a swapped increasing exchange. -/

theorem bool_other_of_ne {b c : Bool} (h : b ≠ c) : b = !c := by
  cases b <;> cases c <;> simp_all

theorem bool_equiv_not (e : Bool ≃ Bool) (b : Bool) : e (!b) = !(e b) := by
  apply bool_other_of_ne
  intro h
  have hh := e.injective h
  cases b <;> contradiction

theorem different_bool_equivs_swap (e f : Bool ≃ Bool) (h : e ≠ f) (b : Bool) :
    e b = f (!b) := by
  have hne : e b ≠ f b := by
    intro he
    apply h
    ext j
    by_cases hj : j=b
    · exact hj.symm ▸ he
    · have hnot : j = !b := bool_other_of_ne hj
      rw [hnot,bool_equiv_not,bool_equiv_not,he]
  rw [bool_equiv_not]
  exact bool_other_of_ne hne

def BranchIncreasing (E : Exchange) (b : Bool) : Prop :=
  ∀ s t u v : ArcParam,
    E.whole.point s ∈ (E.domain b).carrier →
    E.whole.point t ∈ (E.domain b).carrier →
    E.branchMap b (E.whole.point s) = E.whole.point u →
    E.branchMap b (E.whole.point t) = E.whole.point v →
    s < t → u < v

theorem increasing_interval_endpoints (E : Exchange) (b : Bool)
    (l r l' r' : ArcParam) (hlr : l ≤ r) (hlr' : l' ≤ r')
    (hd : (E.domain b).carrier = E.whole.point '' Set.Icc l r)
    (hr : (E.range b).carrier = E.whole.point '' Set.Icc l' r')
    (hinc : BranchIncreasing E b) :
    E.branchMap b (E.whole.point l) = E.whole.point l' ∧
    E.branchMap b (E.whole.point r) = E.whole.point r' := by
  have hdom (t : ArcParam) (ht : t ∈ Set.Icc l r) :
      E.whole.point t ∈ (E.domain b).carrier := by
    rw [hd]
    exact ⟨t,ht,rfl⟩
  have hforward (t : ArcParam) (ht : t ∈ Set.Icc l r) :
      ∃ u ∈ Set.Icc l' r', E.branchMap b (E.whole.point t)=E.whole.point u := by
    have hm : E.branchMap b (E.whole.point t) ∈ (E.range b).carrier := by
      rw [← E.imageEq]
      exact ⟨E.whole.point t,hdom t ht,rfl⟩
    rw [hr] at hm
    obtain ⟨u,hu,he⟩ := hm
    exact ⟨u,hu,he.symm⟩
  have hback (u : ArcParam) (hu : u ∈ Set.Icc l' r') :
      ∃ t ∈ Set.Icc l r, E.branchMap b (E.whole.point t)=E.whole.point u := by
    have hm : E.whole.point u ∈ (E.range b).carrier := by
      rw [hr]
      exact ⟨u,hu,rfl⟩
    rw [← E.imageEq,hd] at hm
    obtain ⟨_,⟨t,ht,rfl⟩,he⟩ := hm
    exact ⟨t,ht,he⟩
  constructor
  · obtain ⟨t,ht,he⟩ := hback l' ⟨le_rfl,hlr'⟩
    obtain ⟨u,hu,he'⟩ := hforward l ⟨le_rfl,hlr⟩
    have ht' : t=l := by
      by_contra hne
      have hlt := lt_of_le_of_ne ht.1 (Ne.symm hne)
      exact (not_lt_of_ge hu.1) (hinc l t u l' (hdom l ⟨le_rfl,hlr⟩)
        (hdom t ht) he' he hlt)
    simpa [ht'] using he
  · obtain ⟨t,ht,he⟩ := hback r' ⟨hlr',le_rfl⟩
    obtain ⟨u,hu,he'⟩ := hforward r ⟨hlr,le_rfl⟩
    have ht' : t=r := by
      by_contra hne
      have hlt := lt_of_le_of_ne ht.2 hne
      exact (not_lt_of_ge hu.2) (hinc t r r' u (hdom t ht)
        (hdom r ⟨hlr,le_rfl⟩) he he' hlt)
    simpa [ht'] using he

theorem prefix_interval (a : Arc) (p : ArcParam) :
    arcPrefix a p = a.point '' Set.Icc ⊥ p := by
  simp [arcPrefix,Set.Icc_bot]

theorem suffix_interval (a : Arc) (p : ArcParam) :
    arcSuffix a p = a.point '' Set.Icc p ⊤ := by
  simp [arcSuffix,Set.Icc_top]

theorem ordered_swapped_endpoints {D : Three} {I : Incidence D} {F : Skeleton I}
    {R : SimpleRay F} {C : Beta.CertifiedCore R} (W : OrderedRootReturn C)
    (hinc : ∀ b, BranchIncreasing W.rootReturn.exchange b) :
    let E := W.rootReturn.exchange
    let A := E.branchMap (W.domainIndex false)
    let B := E.branchMap (W.domainIndex true)
    let p := E.whole.point W.domainOrder.cut
    let q := E.whole.point W.rangeOrder.cut
    A E.whole.start=q ∧ A p=E.whole.finish ∧
      B p=E.whole.start ∧ B E.whole.finish=q := by
  dsimp only
  let E := W.rootReturn.exchange
  have hs := ordered_return_swapped W
  have h0 := different_bool_equivs_swap W.domainIndex W.rangeIndex hs false
  have h1 := different_bool_equivs_swap W.domainIndex W.rangeIndex hs true
  change W.domainIndex false = W.rangeIndex true at h0
  change W.domainIndex true = W.rangeIndex false at h1
  have hd0 := orderedSplit_carrier E.whole _ W.domainOrder false
  have hd1 := orderedSplit_carrier E.whole _ W.domainOrder true
  have hr0 := orderedSplit_carrier E.whole _ W.rangeOrder true
  have hr1 := orderedSplit_carrier E.whole _ W.rangeOrder false
  change (E.domain (W.domainIndex false)).carrier = arcPrefix E.whole W.domainOrder.cut at hd0
  change (E.domain (W.domainIndex true)).carrier = arcSuffix E.whole W.domainOrder.cut at hd1
  change (E.range (W.rangeIndex true)).carrier = arcSuffix E.whole W.rangeOrder.cut at hr0
  change (E.range (W.rangeIndex false)).carrier = arcPrefix E.whole W.rangeOrder.cut at hr1
  have hr0' := (congrArg (fun b => (E.range b).carrier) h0).trans hr0
  have hr1' := (congrArg (fun b => (E.range b).carrier) h1).trans hr1
  rw [prefix_interval] at hd0 hr1'
  rw [suffix_interval] at hd1 hr0'
  have ha := increasing_interval_endpoints E (W.domainIndex false)
    ⊥ W.domainOrder.cut W.rangeOrder.cut ⊤ bot_le le_top hd0 hr0' (hinc _)
  have hb := increasing_interval_endpoints E (W.domainIndex true)
    W.domainOrder.cut ⊤ ⊥ W.rangeOrder.cut le_top bot_le hd1 hr1' (hinc _)
  exact ⟨ha.1,ha.2,hb.1,hb.2⟩

/-- Actual increasing orientation-preserving ordered return: common
center and circularity of the entire certified core. Only construction
of this return and the order/determinant proof remain in this direction. -/
theorem circular_of_increasing_ordered_return {D : Three} {I : Incidence D}
    {F : Skeleton I} {R : SimpleRay F} {C : Beta.CertifiedCore R}
    (W : OrderedRootReturn C) (hinc : ∀ b, BranchIncreasing W.rootReturn.exchange b)
    (hdet : ∀ b, motionDet (W.rootReturn.exchange.branchMap b)=1) :
    C.graph.Circular := by
  let E := W.rootReturn.exchange
  let A := E.branchMap (W.domainIndex false)
  let B := E.branchMap (W.domainIndex true)
  obtain ⟨a,b,_,ha⟩ := isometry_rotation_form A (hdet _)
  obtain ⟨c,d,_,hb⟩ := isometry_rotation_form B (hdet _)
  obtain ⟨hA0,hAp,hBp,hBt⟩ := ordered_swapped_endpoints W hinc
  have hcut := exchange_commute_at_cut A B E.whole.start
    (E.whole.point W.domainOrder.cut) (E.whole.point W.rangeOrder.cut)
    E.whole.finish hA0 hAp hBp hBt
  have hcomm := rotation_coordinates_commute A B a b c d (A 0 0) (A 0 1)
    (B 0 0) (B 0 1) _ ha hb hcut
  have hn : (1-a)^2+b^2 ≠ 0 ∨ (1-c)^2+d^2 ≠ 0 := by
    by_contra! hz
    have ha' : a=1 := by nlinarith only [hz.1,sq_nonneg (1-a),sq_nonneg b]
    have hb' : b=0 := by nlinarith only [hz.1,sq_nonneg (1-a),sq_nonneg b]
    have hc' : c=1 := by nlinarith only [hz.2,sq_nonneg (1-c),sq_nonneg d]
    have hd' : d=0 := by nlinarith only [hz.2,sq_nonneg (1-c),sq_nonneg d]
    have htrans (k : Bool) (x : Plane) (i : Fin 2) :
        E.branchMap k x i=x i+E.branchMap k 0 i := by
      obtain ⟨j,rfl⟩ := W.domainIndex.surjective k
      cases j
      · change A x i=x i+A 0 i
        fin_cases i
        · change A x 0 = x 0 + A 0 0
          simpa [ha',hb'] using (ha x).1
        · change A x 1 = x 1 + A 0 1
          simpa [ha',hb'] using (ha x).2
      · change B x i=x i+B 0 i
        fin_cases i
        · change B x 0 = x 0 + B 0 0
          simpa [hc',hd'] using (hb x).1
        · change B x 1 = x 1 + B 0 1
          simpa [hc',hd'] using (hb x).2
    exact ordered_return_not_two_translations W (E.branchMap false 0)
      (E.branchMap true 0) (htrans false) (htrans true)
  have hfix : ∃ o : Plane, A o=o ∧ B o=o := by
    rcases hn with hn | hn
    · obtain ⟨o,ho,hu⟩ := rotation_coordinates_unique_fixed A a b
        (A 0 0) (A 0 1) hn ha
      exact ⟨o,ho,commuting_preserves_unique_fixed A B hcomm o ho hu⟩
    · obtain ⟨o,ho,hu⟩ := rotation_coordinates_unique_fixed B c d
        (B 0 0) (B 0 1) hn hb
      exact ⟨o,commuting_preserves_unique_fixed B A (fun x => (hcomm x).symm) o ho hu,ho⟩
  obtain ⟨o,hoA,hoB⟩ := hfix
  apply circular_of_ordered_root_fixed C W o
  intro k
  obtain ⟨j,rfl⟩ := W.domainIndex.surjective k
  cases j
  · exact hoA
  · exact hoB

end CurvedDudeney.Gamma
