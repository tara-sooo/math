import CurvedDudeney.Gamma.RoundTwoImpl

set_option autoImplicit false
noncomputable section
namespace CurvedDudeney.Gamma
open Set

/-! A compact embedded arc cannot contain three distinct arms at a
point, or two at one of its endpoints. This is an interval argument,
not an assumption of smoothness of the original Jordan cuts. -/

def chartCoordinate (a : Arc) (p : a.carrier) : ℝ :=
  ((arcChart a).symm p : ℝ)

theorem chartCoordinate_injective (a : Arc) : Function.Injective (chartCoordinate a) := by
  intro p q h
  exact (arcChart a).symm.injective (Subtype.ext h)

theorem chartCoordinate_continuous (a : Arc) : Continuous (chartCoordinate a) :=
  continuous_subtype_val.comp (arcChart a).symm.continuous

theorem chartCoordinate_bounds (a : Arc) (p : a.carrier) :
    0 ≤ chartCoordinate a p ∧ chartCoordinate a p ≤ 1 :=
  ((arcChart a).symm p).property

theorem chartCoordinate_start (a : Arc) (p : a.carrier) (h : p.val=a.start) :
    chartCoordinate a p=0 := by
  let z : ArcParam := ⟨0,by constructor <;> norm_num⟩
  have he : p=arcChart a z := Subtype.ext h
  rw [he]
  simp [chartCoordinate,z]

theorem chartCoordinate_finish (a : Arc) (p : a.carrier) (h : p.val=a.finish) :
    chartCoordinate a p=1 := by
  let z : ArcParam := ⟨1,by constructor <;> norm_num⟩
  have he : p=arcChart a z := Subtype.ext h
  rw [he]
  simp [chartCoordinate,z]

theorem subarc_contains_between (a b : Arc) (hsub : b.carrier ⊆ a.carrier)
    (p q z : a.carrier) (hp : p.val ∈ b.carrier) (hq : q.val ∈ b.carrier)
    (hlo : chartCoordinate a p ≤ chartCoordinate a z)
    (hhi : chartCoordinate a z ≤ chartCoordinate a q) :
    z.val ∈ b.carrier := by
  let f : ArcParam → ℝ := fun t => chartCoordinate a ⟨b.point t,hsub ⟨t,rfl⟩⟩
  have hf : Continuous f :=
    (chartCoordinate_continuous a).comp (b.continuous.subtype_mk _)
  obtain ⟨s,hs⟩ := hp
  obtain ⟨t,ht⟩ := hq
  have hfs : f s=chartCoordinate a p := congrArg (chartCoordinate a) (Subtype.ext hs)
  have hft : f t=chartCoordinate a q := congrArg (chartCoordinate a) (Subtype.ext ht)
  have hz : chartCoordinate a z ∈ Set.range f :=
    intermediate_value_univ s t hf ⟨hfs.symm ▸ hlo,hft.symm ▸ hhi⟩
  obtain ⟨w,hw⟩ := hz
  have he : (⟨b.point w,hsub ⟨w,rfl⟩⟩ : a.carrier)=z :=
    chartCoordinate_injective a hw
  exact ⟨w,congrArg Subtype.val he⟩

theorem same_side_arms_overlap (a b c : Arc) (x : a.carrier)
    (hb : b.carrier ⊆ a.carrier) (hc : c.carrier ⊆ a.carrier)
    (hbs : b.start=x.val) (hcs : c.start=x.val)
    (hm : ∀ y, y ∈ b.carrier → y ∈ c.carrier → y=x.val)
    (p q : a.carrier) (hp : p.val=b.finish) (hq : q.val=c.finish)
    (hs : (chartCoordinate a x < chartCoordinate a p ∧
        chartCoordinate a x < chartCoordinate a q) ∨
      (chartCoordinate a p < chartCoordinate a x ∧
        chartCoordinate a q < chartCoordinate a x)) : False := by
  have hxb : x.val ∈ b.carrier := by rw [← hbs]; exact ⟨_,rfl⟩
  have hxc : x.val ∈ c.carrier := by rw [← hcs]; exact ⟨_,rfl⟩
  have hpb : p.val ∈ b.carrier := by rw [hp]; exact ⟨_,rfl⟩
  have hqc : q.val ∈ c.carrier := by rw [hq]; exact ⟨_,rfl⟩
  have hpne : p.val ≠ x.val := by
    rw [hp,← hbs]
    exact (Alpha.arc_start_ne_finish b).symm
  have hqne : q.val ≠ x.val := by
    rw [hq,← hcs]
    exact (Alpha.arc_start_ne_finish c).symm
  rcases hs with ⟨hxp,hxq⟩ | ⟨hpx,hqx⟩
  · rcases le_total (chartCoordinate a p) (chartCoordinate a q) with h | h
    · exact hpne (hm _ hpb (subarc_contains_between a c hc x q p hxc hqc hxp.le h))
    · exact hqne (hm _ (subarc_contains_between a b hb x p q hxb hpb hxq.le h) hqc)
  · rcases le_total (chartCoordinate a p) (chartCoordinate a q) with h | h
    · exact hqne (hm _ (subarc_contains_between a b hb p x q hpb hxb h hqx.le) hqc)
    · exact hpne (hm _ hpb (subarc_contains_between a c hc q x p hqc hxc h hpx.le))

theorem arc_no_three_arms (a : Arc) (x : Plane) (arms : Fin 3 → Arc)
    (hstart : ∀ i, (arms i).start=x)
    (hsub : ∀ i, (arms i).carrier ⊆ a.carrier)
    (hmeet : ∀ i j, i ≠ j → ∀ y, y ∈ (arms i).carrier →
      y ∈ (arms j).carrier → y=x) : False := by
  have hx : x ∈ a.carrier := hsub 0 (by rw [← hstart 0]; exact ⟨_,rfl⟩)
  let X : a.carrier := ⟨x,hx⟩
  let P (i : Fin 3) : a.carrier := ⟨(arms i).finish,hsub i ⟨_,rfl⟩⟩
  have hne (i : Fin 3) : chartCoordinate a (P i) ≠ chartCoordinate a X := by
    intro h
    have he := congrArg Subtype.val (chartCoordinate_injective a h)
    exact (Alpha.arc_start_ne_finish (arms i)) ((hstart i).trans he.symm)
  let s (i : Fin 3) : Bool := if chartCoordinate a X < chartCoordinate a (P i) then true else false
  obtain ⟨i,j,hij,he⟩ := Fintype.exists_ne_map_eq_of_card_lt s (by simp)
  have hs : (chartCoordinate a X < chartCoordinate a (P i) ∧
      chartCoordinate a X < chartCoordinate a (P j)) ∨
      (chartCoordinate a (P i) < chartCoordinate a X ∧
      chartCoordinate a (P j) < chartCoordinate a X) := by
    by_cases hi : chartCoordinate a X < chartCoordinate a (P i)
    · have hj : chartCoordinate a X < chartCoordinate a (P j) := by
        by_contra hn
        simp [s,hi,hn] at he
      exact Or.inl ⟨hi,hj⟩
    · have hj : ¬ chartCoordinate a X < chartCoordinate a (P j) := by
        intro hn
        simp [s,hi,hn] at he
      exact Or.inr ⟨lt_of_le_of_ne (le_of_not_gt hi) (hne i),
        lt_of_le_of_ne (le_of_not_gt hj) (hne j)⟩
  exact same_side_arms_overlap a (arms i) (arms j) X (hsub i) (hsub j)
    (hstart i) (hstart j) (hmeet i j hij) (P i) (P j) rfl rfl hs

theorem arc_two_arms_not_endpoint (a b c : Arc) (x : Plane)
    (hbs : b.start=x) (hcs : c.start=x)
    (hb : b.carrier ⊆ a.carrier) (hc : c.carrier ⊆ a.carrier)
    (hm : ∀ y, y ∈ b.carrier → y ∈ c.carrier → y=x) :
    x ≠ a.start ∧ x ≠ a.finish := by
  have hx : x ∈ a.carrier := hb (by rw [← hbs]; exact ⟨_,rfl⟩)
  let X : a.carrier := ⟨x,hx⟩
  let P : a.carrier := ⟨b.finish,hb ⟨_,rfl⟩⟩
  let Q : a.carrier := ⟨c.finish,hc ⟨_,rfl⟩⟩
  have hp : chartCoordinate a P ≠ chartCoordinate a X := by
    intro he
    exact Alpha.arc_start_ne_finish b (hbs.trans
      (congrArg Subtype.val (chartCoordinate_injective a he)).symm)
  have hq : chartCoordinate a Q ≠ chartCoordinate a X := by
    intro he
    exact Alpha.arc_start_ne_finish c (hcs.trans
      (congrArg Subtype.val (chartCoordinate_injective a he)).symm)
  have hp' := chartCoordinate_bounds a P
  have hq' := chartCoordinate_bounds a Q
  constructor
  · intro he
    have hx' := chartCoordinate_start a X he
    exact same_side_arms_overlap a b c X hb hc hbs hcs hm P Q rfl rfl
      (Or.inl ⟨by rw [hx']; exact lt_of_le_of_ne hp'.1 (by rw [hx'] at hp; exact hp.symm),
        by rw [hx']; exact lt_of_le_of_ne hq'.1 (by rw [hx'] at hq; exact hq.symm)⟩)
  · intro he
    have hx' := chartCoordinate_finish a X he
    exact same_side_arms_overlap a b c X hb hc hbs hcs hm P Q rfl rfl
      (Or.inr ⟨by rw [hx']; exact lt_of_le_of_ne hp'.2 (by rw [hx'] at hp; exact hp),
        by rw [hx']; exact lt_of_le_of_ne hq'.2 (by rw [hx'] at hq; exact hq)⟩)

/-! Actual normal subarcs, retaining their linear parameter and
membership in the actual first or second cut. -/

def lineArm (N : ℝ → Plane) (hc : Continuous N) (hi : Function.Injective N)
    (u w : ℝ) (hne : u ≠ w) : Arc where
  point := fun t => N ((1-(t:ℝ))*u+(t:ℝ)*w)
  continuous := hc.comp (by fun_prop)
  injective := by
    intro s t he
    have hh := hi he
    have hz : ((s:ℝ)-(t:ℝ))*(u-w)=0 := by nlinarith only [hh]
    exact Subtype.ext (sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_right (sub_ne_zero.mpr hne)))

theorem lineArm_start (N : ℝ → Plane) (hc : Continuous N) (hi : Function.Injective N)
    (u w : ℝ) (hne : u ≠ w) : (lineArm N hc hi u w hne).start=N u := by
  change N ((1-(0:ℝ))*u+0*w)=N u
  simp

theorem lineArm_between (N : ℝ → Plane) (hc : Continuous N) (hi : Function.Injective N)
    (u w : ℝ) (hne : u ≠ w) {p : Plane}
    (hp : p ∈ (lineArm N hc hi u w hne).carrier) :
    ∃ r : ℝ, min u w ≤ r ∧ r ≤ max u w ∧ p=N r := by
  obtain ⟨t,rfl⟩ := hp
  refine ⟨(1-(t:ℝ))*u+(t:ℝ)*w,?_,?_,rfl⟩
  rcases le_total u w with h | h
  · rw [min_eq_left h]
    nlinarith only [mul_nonneg t.property.1 (sub_nonneg.mpr h)]
  · rw [min_eq_right h]
    nlinarith only [mul_nonneg (sub_nonneg.mpr t.property.2) (sub_nonneg.mpr h)]
  · rcases le_total u w with h | h
    · rw [max_eq_right h]
      nlinarith only [mul_nonneg (sub_nonneg.mpr t.property.2) (sub_nonneg.mpr h)]
    · rw [max_eq_left h]
      nlinarith only [mul_nonneg t.property.1 (sub_nonneg.mpr h)]

theorem baseNormal_continuous (x : ℝ) : Continuous (baseNormal x) := by
  unfold baseNormal
  exact Eta.point_continuous continuous_const continuous_id

theorem leftNormal_continuous (t : ℝ) : Continuous (leftNormal t) := by
  unfold leftNormal
  exact Eta.point_continuous (by fun_prop) (by fun_prop)

theorem baseNormal_injective (x : ℝ) : Function.Injective (baseNormal x) := by
  intro u v h
  have he := congrArg (fun p : Plane => p 1) h
  simpa [baseNormal] using he

theorem leftNormal_injective (t : ℝ) : Function.Injective (leftNormal t) := by
  intro u v h
  have he := congrArg (fun p : Plane => p 1) h
  simp [leftNormal] at he
  linarith only [he]

theorem normal_unique_intersection (x t u v r s : ℝ)
    (h : baseNormal x u=leftNormal t v)
    (h' : baseNormal x r=leftNormal t s) : r=u ∧ s=v := by
  have h0 := congrArg (fun p : Plane => p 0) h
  have h1 := congrArg (fun p : Plane => p 1) h
  have h0' := congrArg (fun p : Plane => p 0) h'
  have h1' := congrArg (fun p : Plane => p 1) h'
  simp [baseNormal,leftNormal] at h0 h1 h0' h1'
  have hh : Real.sqrt 3 ≠ 0 := ne_of_gt (Real.sqrt_pos.2 (by norm_num))
  have hv : (s-v)*Real.sqrt 3=0 := by nlinarith only [h0,h0']
  have hvs := sub_eq_zero.mp ((mul_eq_zero.mp hv).resolve_right hh)
  exact ⟨by linarith only [h1,h1',hvs],hvs⟩

/-- A full normal segment through an interior parameter cannot meet
an endpoint of the compact arc containing it. -/
theorem normal_segment_point_open (N : ℝ → Plane) (hc : Continuous N)
    (hi : Function.Injective N) (a : Arc) (L u : ℝ) (hu : 0<u) (hu' : u<L)
    (hsub : ∀ r, 0≤r → r≤L → N r ∈ a.carrier) :
    N u ∈ Beta.arcOpen a := by
  let b := lineArm N hc hi u 0 (ne_of_gt hu)
  let c := lineArm N hc hi u L (ne_of_lt hu')
  have hb : b.carrier ⊆ a.carrier := by
    intro p hp
    obtain ⟨r,hr,hr',he⟩ := lineArm_between N hc hi u 0 _ hp
    rw [min_eq_right hu.le] at hr
    rw [max_eq_left hu.le] at hr'
    rw [he]
    exact hsub r hr (hr'.trans hu'.le)
  have hc' : c.carrier ⊆ a.carrier := by
    intro p hp
    obtain ⟨r,hr,hr',he⟩ := lineArm_between N hc hi u L _ hp
    rw [min_eq_left hu'.le] at hr
    rw [max_eq_right hu'.le] at hr'
    rw [he]
    exact hsub r (hu.le.trans hr) hr'
  have hm : ∀ p, p ∈ b.carrier → p ∈ c.carrier → p=N u := by
    intro p hp hq
    obtain ⟨r,_,hr,he⟩ := lineArm_between N hc hi u 0 _ hp
    obtain ⟨s,hs,_,hf⟩ := lineArm_between N hc hi u L _ hq
    rw [max_eq_left hu.le] at hr
    rw [min_eq_left hu'.le] at hs
    have hrs := hi (he.symm.trans hf)
    have hru : r=u := by linarith only [hr,hs,hrs]
    rw [he,hru]
  have hne := arc_two_arms_not_endpoint a b c (N u)
    (lineArm_start _ _ _ _ _ _) (lineArm_start _ _ _ _ _ _) hb hc' hm
  refine ⟨hsub u hu.le hu'.le,?_⟩
  simpa using hne

/-- Two transversely crossing normals cannot be contained in a single
original Jordan arc, even with arbitrary other parts of that arc. -/
theorem same_arc_normals_impossible (a : Arc) (x t u v L : ℝ)
    (hu : 0<u) (hu' : u<L) (_hv : 0<v) (hv' : v<L)
    (he : baseNormal x u=leftNormal t v)
    (hb : ∀ r, 0≤r → r≤L → baseNormal x r ∈ a.carrier)
    (hc : ∀ r, 0≤r → r≤L → leftNormal t r ∈ a.carrier) : False := by
  let N := baseNormal x
  let M := leftNormal t
  let cN := baseNormal_continuous x
  let iN := baseNormal_injective x
  let cM := leftNormal_continuous t
  let iM := leftNormal_injective t
  let b := lineArm N cN iN u 0 (ne_of_gt hu)
  let c := lineArm N cN iN u L (ne_of_lt hu')
  let d := lineArm M cM iM v L (ne_of_lt hv')
  have hbs : b.start=N u := lineArm_start _ _ _ _ _ _
  have hcs : c.start=N u := lineArm_start _ _ _ _ _ _
  have hds : d.start=M v := lineArm_start _ _ _ _ _ _
  have hbb : b.carrier ⊆ a.carrier := by
    intro p hp
    obtain ⟨r,hr,hr',hpr⟩ := lineArm_between N cN iN u 0 _ hp
    rw [min_eq_right hu.le] at hr
    rw [max_eq_left hu.le] at hr'
    rw [hpr]
    exact hb r hr (hr'.trans hu'.le)
  have hcc : c.carrier ⊆ a.carrier := by
    intro p hp
    obtain ⟨r,hr,hr',hpr⟩ := lineArm_between N cN iN u L _ hp
    rw [min_eq_left hu'.le] at hr
    rw [max_eq_right hu'.le] at hr'
    rw [hpr]
    exact hb r (hu.le.trans hr) hr'
  have hdd : d.carrier ⊆ a.carrier := by
    intro p hp
    obtain ⟨r,hr,hr',hpr⟩ := lineArm_between M cM iM v L _ hp
    rw [min_eq_left hv'.le] at hr
    rw [max_eq_right hv'.le] at hr'
    rw [hpr]
    exact hc r (_hv.le.trans hr) hr'
  have hbc : ∀ p, p ∈ b.carrier → p ∈ c.carrier → p=N u := by
    intro p hp hq
    obtain ⟨r,_,hr,hpr⟩ := lineArm_between N cN iN u 0 _ hp
    obtain ⟨s,hs,_,hps⟩ := lineArm_between N cN iN u L _ hq
    rw [max_eq_left hu.le] at hr
    rw [min_eq_left hu'.le] at hs
    have hrs := iN (hpr.symm.trans hps)
    have hru : r=u := by linarith only [hr,hs,hrs]
    rw [hpr,hru]
  have hbd : ∀ p, p ∈ b.carrier → p ∈ d.carrier → p=N u := by
    intro p hp hq
    obtain ⟨r,_,_,hpr⟩ := lineArm_between N cN iN u 0 _ hp
    obtain ⟨s,_,_,hps⟩ := lineArm_between M cM iM v L _ hq
    have hh := normal_unique_intersection x t u v r s he (hpr.symm.trans hps)
    rw [hpr,hh.1]
  have hcd : ∀ p, p ∈ c.carrier → p ∈ d.carrier → p=N u := by
    intro p hp hq
    obtain ⟨r,_,_,hpr⟩ := lineArm_between N cN iN u L _ hp
    obtain ⟨s,_,_,hps⟩ := lineArm_between M cM iM v L _ hq
    have hh := normal_unique_intersection x t u v r s he (hpr.symm.trans hps)
    rw [hpr,hh.1]
  let arms : Fin 3 → Arc := ![b,c,d]
  apply arc_no_three_arms a (N u) arms
  · intro i
    fin_cases i
    · exact hbs
    · exact hcs
    · exact hds.trans he.symm
  · intro i
    fin_cases i
    · exact hbb
    · exact hcc
    · exact hdd
  · intro i j hne p hp hq
    fin_cases i <;> fin_cases j
    · contradiction
    · exact hbc p hp hq
    · exact hbd p hp hq
    · exact hbc p hq hp
    · contradiction
    · exact hcd p hp hq
    · exact hbd p hq hp
    · exact hcd p hq hp
    · contradiction

/-- If the two full normal segments are assigned to either of the two
actual cuts, every assignment is contradictory. In the distinct-cut
case the crossing is forced away from the second cut's endpoints. -/
theorem actual_cut_normals_impossible {D : Three} (I : Incidence D)
    (x t : ℝ) (hx : baseNormal x equalAreaSide ∈ triangle)
    (ht : leftNormal t equalAreaSide ∈ triangle)
    (hbase : (∀ r, 0≤r → r≤equalAreaSide → baseNormal x r ∈ I.source.first.cut.arc.carrier) ∨
      (∀ r, 0≤r → r≤equalAreaSide → baseNormal x r ∈ I.source.second.cut.arc.carrier))
    (hleft : (∀ r, 0≤r → r≤equalAreaSide → leftNormal t r ∈ I.source.first.cut.arc.carrier) ∨
      (∀ r, 0≤r → r≤equalAreaSide → leftNormal t r ∈ I.source.second.cut.arc.carrier)) : False := by
  obtain ⟨u,v,hu,hu',hv,hv',he⟩ := actual_normal_crossing x t hx ht
  rcases hbase with hb | hb <;> rcases hleft with hc | hc
  · exact same_arc_normals_impossible _ x t u v _ hu hu' hv hv' he hb hc
  · have hopen := normal_segment_point_open (leftNormal t)
      (leftNormal_continuous t) (leftNormal_injective t) _ _ v hv hv' hc
    exact Set.disjoint_left.mp (actual_two_cut_interiors_disjoint Alpha.jordanPieceTopology I.source)
      (hb u hu.le hu'.le) (he.symm ▸ hopen)
  · have hopen := normal_segment_point_open (baseNormal x)
      (baseNormal_continuous x) (baseNormal_injective x) _ _ u hu hu' hb
    exact Set.disjoint_left.mp (actual_two_cut_interiors_disjoint Alpha.jordanPieceTopology I.source)
      (hc v hv.le hv'.le) (he ▸ hopen)
  · exact same_arc_normals_impossible _ x t u v _ hu hu' hv hv' he hb hc

end CurvedDudeney.Gamma
