import CurvedDudeney.StraightClosure
import CurvedDudeney.Alpha.Small
import CurvedDudeney.Gamma.TerminalR2

set_option autoImplicit false
noncomputable section
namespace CurvedDudeney.Eta
open Set

/-- The asymmetric crossing estimate, with height h and base length 2.
No equality between the normal lengths is needed. -/
theorem asymmetric_normal_parameters (h L M x t : ℝ)
    (hh : 0 < h) (hsq : h*h = 3)
    (_hL : 0 < L) (_hM : 0 < M)
    (hxlo : L/h ≤ x) (hxhi : x ≤ 2-L/h)
    (htlo : M/h ≤ t) (hthi : t ≤ 2-M/h)
    (hLM : 2*L+M > 2*h) (hML : L+2*M > 2*h) :
    0 < (2*t-x)/h ∧ (2*t-x)/h < L ∧
      0 < (2*x-t)/h ∧ (2*x-t)/h < M := by
  have hl : (L/h)*h = L := div_mul_cancel₀ L (ne_of_gt hh)
  have hm : (M/h)*h = M := div_mul_cancel₀ M (ne_of_gt hh)
  have hl3 : 3*(L/h) = L*h := by
    calc
      3*(L/h) = (h*h)*(L/h) := by rw [hsq]
      _ = ((L/h)*h)*h := by ring
      _ = L*h := by rw [hl]
  have hm3 : 3*(M/h) = M*h := by
    calc
      3*(M/h) = (h*h)*(M/h) := by rw [hsq]
      _ = ((M/h)*h)*h := by ring
      _ = M*h := by rw [hm]
  have h1 : 2 < 2*(L/h)+M/h := by
    by_contra! H
    have hp := mul_nonneg (sub_nonneg.mpr H) hh.le
    nlinarith only [hl,hm,hLM,hp]
  have h2 : 2 < L/h+2*(M/h) := by
    by_contra! H
    have hp := mul_nonneg (sub_nonneg.mpr H) hh.le
    nlinarith only [hl,hm,hML,hp]
  refine ⟨(lt_div_iff₀ hh).mpr ?_, (div_lt_iff₀ hh).mpr ?_,
    (lt_div_iff₀ hh).mpr ?_, (div_lt_iff₀ hh).mpr ?_⟩ <;> linarith

theorem asymmetricNormalCrossing : AsymmetricNormalCrossing := by
  intro L M x t hL hM hxlo hxhi htlo hthi hLM hML
  exact asymmetric_normal_parameters (Real.sqrt 3) L M x t
    (Real.sqrt_pos.2 (by norm_num))
    (by nlinarith only [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)])
    hL hM hxlo hxhi htlo hthi hLM hML

/-- Endpoint containment alone bounds both roots of the two normalized
inward normals. This is the unequal-length version of the earlier result. -/
theorem asymmetric_normal_bounds (L M x t : ℝ)
    (hx : Gamma.baseNormal x L ∈ triangle)
    (ht : Gamma.leftNormal t M ∈ triangle) :
    L / Real.sqrt 3 ≤ x ∧ x ≤ 2-L/Real.sqrt 3 ∧
    M / Real.sqrt 3 ≤ t ∧ t ≤ 2-M/Real.sqrt 3 := by
  let h := Real.sqrt 3
  have hh : 0 < h := Real.sqrt_pos.2 (by norm_num)
  have hsq : h*h=3 := by
    dsimp [h]
    nlinarith only [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
  simp only [Gamma.baseNormal, triangle, Set.mem_setOf_eq, point_zero, point_one] at hx
  simp only [Gamma.leftNormal, triangle, Set.mem_setOf_eq, point_zero, point_one] at ht
  change 0 ≤ L ∧ L ≤ h*x ∧ L ≤ h*(2-x) at hx
  change 0 ≤ h*t/2-M/2 ∧ h*t/2-M/2 ≤ h*(t/2+M*(h/2)) ∧
    h*t/2-M/2 ≤ h*(2-(t/2+M*(h/2))) at ht
  have hmul : h*(M*(h/2))=3*M/2 := by
    calc
      _ = (h*h)*M/2 := by ring
      _ = _ := by rw [hsq]
  have hxlo : L/h ≤ x := (div_le_iff₀ hh).2 (by linarith only [hx.2.1])
  have hxhi : x ≤ 2-L/h := by
    have hx' : L/h ≤ 2-x := (div_le_iff₀ hh).2 (by nlinarith only [hx.2.2])
    linarith
  have htlo : M/h ≤ t := (div_le_iff₀ hh).2 (by linarith only [ht.1])
  have hthi : t ≤ 2-M/h := by
    have ht' : M/h ≤ 2-t := (div_le_iff₀ hh).2 (by nlinarith only [ht.2.2,hmul])
    linarith
  exact ⟨hxlo,hxhi,htlo,hthi⟩

theorem actual_asymmetric_normal_crossing (L M x t : ℝ)
    (hL : 0<L) (hM : 0<M)
    (hx : Gamma.baseNormal x L ∈ triangle)
    (ht : Gamma.leftNormal t M ∈ triangle)
    (hLM : 2*L+M > 2*Real.sqrt 3) (hML : L+2*M > 2*Real.sqrt 3) :
    ∃ u v : ℝ, 0<u ∧ u<L ∧ 0<v ∧ v<M ∧
      Gamma.baseNormal x u = Gamma.leftNormal t v := by
  let h := Real.sqrt 3
  have hh : 0<h := Real.sqrt_pos.2 (by norm_num)
  have hsq : h*h=3 := by
    dsimp [h]
    nlinarith only [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
  obtain ⟨hxlo,hxhi,htlo,hthi⟩ := asymmetric_normal_bounds L M x t hx ht
  obtain ⟨hu,hu',hv,hv'⟩ := asymmetric_normal_parameters h L M x t hh hsq
    hL hM hxlo hxhi htlo hthi hLM hML
  obtain ⟨h0,h1⟩ := Gamma.perpendicular_coordinate_meeting h x t hh hsq
  refine ⟨(2*t-x)/h,(2*x-t)/h,hu,hu',hv,hv',?_⟩
  ext i
  fin_cases i
  · change Gamma.baseNormal x ((2*t-x)/h) 0 = Gamma.leftNormal t ((2*x-t)/h) 0
    simpa only [Gamma.baseNormal,Gamma.leftNormal,point_zero] using h0
  · change Gamma.baseNormal x ((2*t-x)/h) 1 = Gamma.leftNormal t ((2*x-t)/h) 1
    simpa only [Gamma.baseNormal,Gamma.leftNormal,point_one] using h1

/-- Three disjoint arms at a crossing of two embedded parametrized
segments contradict containment in a single Jordan arc. The functions
need not be straight; only injectivity and unique intersection matter. -/
theorem crossing_segments_not_in_arc (a : Arc) (N P : ℝ → Plane)
    (cN : Continuous N) (cP : Continuous P)
    (iN : Function.Injective N) (iP : Function.Injective P)
    (L M u v : ℝ) (hu : 0<u) (hu' : u<L) (hv : 0<v) (hv' : v<M)
    (he : N u=P v)
    (unique : ∀ r s : ℝ, N r=P s → r=u ∧ s=v)
    (hb : ∀ r, 0 ≤ r → r ≤ L → N r ∈ a.carrier)
    (hc : ∀ r, 0 ≤ r → r ≤ M → P r ∈ a.carrier) : False := by
  let b := Gamma.lineArm N cN iN u 0 (ne_of_gt hu)
  let c := Gamma.lineArm N cN iN u L (ne_of_lt hu')
  let d := Gamma.lineArm P cP iP v M (ne_of_lt hv')
  have hbs : b.start=N u := Gamma.lineArm_start _ _ _ _ _ _
  have hcs : c.start=N u := Gamma.lineArm_start _ _ _ _ _ _
  have hds : d.start=P v := Gamma.lineArm_start _ _ _ _ _ _
  have hbb : b.carrier ⊆ a.carrier := by
    intro p hp
    obtain ⟨r,hr,hr',hpr⟩ := Gamma.lineArm_between N cN iN u 0 _ hp
    rw [min_eq_right hu.le] at hr
    rw [max_eq_left hu.le] at hr'
    rw [hpr]
    exact hb r hr (hr'.trans hu'.le)
  have hcc : c.carrier ⊆ a.carrier := by
    intro p hp
    obtain ⟨r,hr,hr',hpr⟩ := Gamma.lineArm_between N cN iN u L _ hp
    rw [min_eq_left hu'.le] at hr
    rw [max_eq_right hu'.le] at hr'
    rw [hpr]
    exact hb r (hu.le.trans hr) hr'
  have hdd : d.carrier ⊆ a.carrier := by
    intro p hp
    obtain ⟨r,hr,hr',hpr⟩ := Gamma.lineArm_between P cP iP v M _ hp
    rw [min_eq_left hv'.le] at hr
    rw [max_eq_right hv'.le] at hr'
    rw [hpr]
    exact hc r (hv.le.trans hr) hr'
  have hbc : ∀ p, p ∈ b.carrier → p ∈ c.carrier → p=N u := by
    intro p hp hq
    obtain ⟨r,_,hr,hpr⟩ := Gamma.lineArm_between N cN iN u 0 _ hp
    obtain ⟨s,hs,_,hps⟩ := Gamma.lineArm_between N cN iN u L _ hq
    rw [max_eq_left hu.le] at hr
    rw [min_eq_left hu'.le] at hs
    have hrs := iN (hpr.symm.trans hps)
    have hru : r=u := by linarith only [hr,hs,hrs]
    rw [hpr,hru]
  have hbd : ∀ p, p ∈ b.carrier → p ∈ d.carrier → p=N u := by
    intro p hp hq
    obtain ⟨r,_,_,hpr⟩ := Gamma.lineArm_between N cN iN u 0 _ hp
    obtain ⟨s,_,_,hps⟩ := Gamma.lineArm_between P cP iP v M _ hq
    rw [hpr,(unique r s (hpr.symm.trans hps)).1]
  have hcd : ∀ p, p ∈ c.carrier → p ∈ d.carrier → p=N u := by
    intro p hp hq
    obtain ⟨r,_,_,hpr⟩ := Gamma.lineArm_between N cN iN u L _ hp
    obtain ⟨s,_,_,hps⟩ := Gamma.lineArm_between P cP iP v M _ hq
    rw [hpr,(unique r s (hpr.symm.trans hps)).1]
  let arms : Fin 3 → Arc := ![b,c,d]
  apply Gamma.arc_no_three_arms a (N u) arms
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

/-- All four actual-cut assignments of the two crossing normals fail.
No finite residual, synchronized graph, or circularity premise occurs. -/
theorem actual_asymmetric_cut_normals_impossible {D : Three} (I : Incidence D)
    (L M x t : ℝ) (hL : 0<L) (hM : 0<M)
    (hx : Gamma.baseNormal x L ∈ triangle)
    (ht : Gamma.leftNormal t M ∈ triangle)
    (hLM : 2*L+M > 2*Real.sqrt 3) (hML : L+2*M > 2*Real.sqrt 3)
    (hb : (∀ r, 0 ≤ r → r ≤ L → Gamma.baseNormal x r ∈ I.source.first.cut.arc.carrier) ∨
      (∀ r, 0 ≤ r → r ≤ L → Gamma.baseNormal x r ∈ I.source.second.cut.arc.carrier))
    (hc : (∀ r, 0 ≤ r → r ≤ M → Gamma.leftNormal t r ∈ I.source.first.cut.arc.carrier) ∨
      (∀ r, 0 ≤ r → r ≤ M → Gamma.leftNormal t r ∈ I.source.second.cut.arc.carrier)) : False := by
  obtain ⟨u,v,hu,hu',hv,hv',he⟩ := actual_asymmetric_normal_crossing L M x t hL hM hx ht hLM hML
  have same (a : Arc)
      (hba : ∀ r, 0 ≤ r → r ≤ L → Gamma.baseNormal x r ∈ a.carrier)
      (hca : ∀ r, 0 ≤ r → r ≤ M → Gamma.leftNormal t r ∈ a.carrier) : False :=
    crossing_segments_not_in_arc a _ _ (Gamma.baseNormal_continuous x)
      (Gamma.leftNormal_continuous t) (Gamma.baseNormal_injective x)
      (Gamma.leftNormal_injective t) L M u v hu hu' hv hv' he
      (fun r s hs => Gamma.normal_unique_intersection x t u v r s he hs) hba hca
  rcases hb with hb | hb <;> rcases hc with hc | hc
  · exact same _ hb hc
  · have hopen := Gamma.normal_segment_point_open (Gamma.leftNormal t)
      (Gamma.leftNormal_continuous t) (Gamma.leftNormal_injective t) _ _ v hv hv' hc
    exact Set.disjoint_left.mp (Gamma.actual_two_cut_interiors_disjoint Alpha.jordanPieceTopology I.source)
      (hb u hu.le hu'.le) (he.symm ▸ hopen)
  · have hopen := Gamma.normal_segment_point_open (Gamma.baseNormal x)
      (Gamma.baseNormal_continuous x) (Gamma.baseNormal_injective x) _ _ u hu hu' hb
    exact Set.disjoint_left.mp (Gamma.actual_two_cut_interiors_disjoint Alpha.jordanPieceTopology I.source)
      (hc v hv.le hv'.le) (he ▸ hopen)
  · exact same _ hb hc

/-- Equality in the one-dimensional diameter bound. -/
theorem interval_diameter_eq {s x y : ℝ}
    (hx0 : 0 ≤ x) (hx1 : x ≤ s) (hy0 : 0 ≤ y) (hy1 : y ≤ s)
    (he : (x-y)^2=s^2) :
    (x=0 ∧ y=s) ∨ (x=s ∧ y=0) := by
  have hz : (s-(x-y))*(s+(x-y))=0 := by nlinarith only [he]
  rcases mul_eq_zero.mp hz with h | h
  · right
    constructor <;> linarith
  · left
    constructor <;> linarith

theorem square_diameter_eq_first {s : ℝ} {p q : Plane}
    (hp : p ∈ square s) (hq : q ∈ square s)
    (he : dist p q ^ 2 = 2*s^2) :
    (p 0=0 ∧ q 0=s) ∨ (p 0=s ∧ q 0=0) := by
  change 0 ≤ p 0 ∧ p 0 ≤ s ∧ 0 ≤ p 1 ∧ p 1 ≤ s at hp
  change 0 ≤ q 0 ∧ q 0 ≤ s ∧ 0 ≤ q 1 ∧ q 1 ≤ s at hq
  have h0 : (p 0-q 0)^2 ≤ s^2 := by
    nlinarith only [mul_nonneg (show 0 ≤ s-(p 0-q 0) by linarith [hp.1, hp.2.1, hq.1, hq.2.1])
      (show 0 ≤ s+(p 0-q 0) by linarith [hp.1, hp.2.1, hq.1, hq.2.1])]
  have h1 : (p 1-q 1)^2 ≤ s^2 := by
    nlinarith only [mul_nonneg (show 0 ≤ s-(p 1-q 1) by linarith [hp.2.2.1, hp.2.2.2, hq.2.2.1, hq.2.2.2])
      (show 0 ≤ s+(p 1-q 1) by linarith [hp.2.2.1, hp.2.2.2, hq.2.2.1, hq.2.2.2])]
  rw [dist_eq_norm, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two] at he
  simp only [PiLp.sub_apply] at he
  exact interval_diameter_eq hp.1 hp.2.1 hq.1 hq.2.1 (by linarith)

/-- In a positive square no three points are pairwise at its diameter. -/
theorem square_no_three_diameter {s : ℝ} (hs : 0<s) {p q r : Plane}
    (hp : p ∈ square s) (hq : q ∈ square s) (hr : r ∈ square s)
    (hpq : dist p q ^ 2=2*s^2) (hpr : dist p r ^ 2=2*s^2)
    (hqr : dist q r ^ 2=2*s^2) : False := by
  rcases square_diameter_eq_first hp hq hpq with h1 | h1 <;>
    rcases square_diameter_eq_first hp hr hpr with h2 | h2 <;>
    rcases square_diameter_eq_first hq hr hqr with h3 | h3 <;>
    rcases h1 with ⟨h1a,h1b⟩ <;> rcases h2 with ⟨h2a,h2b⟩ <;>
    rcases h3 with ⟨h3a,h3b⟩ <;> linarith

/-- The noncoincident apex case of the opposite-corner argument:
a cone of angle at most pi/3 supplies the displayed cosine inequality.
No regularity or boundary assumption occurs in this scalar/geometric step. -/
theorem square_diameter_cone_impossible {s : ℝ} (hs : 0<s) {o p q : Plane}
    (ho : o ∈ square s) (hp : p ∈ square s) (hq : q ∈ square s)
    (hop : o ≠ p) (hoq : o ≠ q)
    (hd : dist p q ^ 2=2*s^2)
    (hcone : dist p q ^ 2 ≤ dist o p ^ 2 + dist o q ^ 2 - dist o p * dist o q) :
    False := by
  have hp' : 0 < dist o p := dist_pos.mpr hop
  have hq' : 0 < dist o q := dist_pos.mpr hoq
  have hd' : 0 < dist p q := by
    by_contra! h
    have hz : dist p q = 0 := le_antisymm h dist_nonneg
    rw [hz] at hd
    nlinarith only [hd,sq_pos_of_ne_zero (ne_of_gt hs)]
  have hpbound := Alpha.square_dist_sq_le ho hp
  have hqbound := Alpha.square_dist_sq_le ho hq
  have hple : dist o p ≤ dist p q := by
    by_contra! h
    nlinarith only [hpbound,hd,mul_pos (sub_pos.mpr h)
      (show 0 < dist o p + dist p q by linarith)]
  have hqle : dist o q ≤ dist p q := by
    by_contra! h
    nlinarith only [hqbound,hd,mul_pos (sub_pos.mpr h)
      (show 0 < dist o q + dist p q by linarith)]
  obtain ⟨hpe,hqe⟩ := Gamma.triangle_cone_diameter_equality
    (dist o p) (dist o q) (dist p q) hd' hp' hple hq' hqle (by nlinarith only [hcone])
  exact square_no_three_diameter hs ho hp hq (by rw [hpe,hd]) (by rw [hqe,hd]) hd

/-- At a coincident apex, the two unit side rays imply the two
linear projection bounds in barycentric coordinates. These bounds
are incompatible with the prescribed diagonal distance. -/
theorem coincident_apex_barycentric_impossible (u v : ℝ)
    (_hu : 0 ≤ u) (hv : 0 ≤ v) (hsum : u+v ≤ 1)
    (hleft : equalAreaSide ≤ 2*u+v) (hright : equalAreaSide ≤ u+2*v)
    (hd : 4*(u^2+u*v+v^2)=2*equalAreaSide^2) : False := by
  have ha2 := Alpha.equalAreaSide_sq
  have ha0 : 0 ≤ equalAreaSide := Real.sqrt_nonneg _
  have ha13 : (13/10:ℝ)<equalAreaSide := by
    by_contra! h
    have hprod := mul_nonneg (sub_nonneg.mpr h)
      (show 0 ≤ equalAreaSide+13/10 by linarith)
    have hh : (1732/1000:ℝ)<Real.sqrt 3 := h_bounds.1
    nlinarith only [ha2,hprod,hh]
  have ha17 : equalAreaSide^2 < 7/4 := by
    have hh : Real.sqrt 3 < (1733/1000:ℝ) := h_bounds.2
    linarith only [ha2,hh]
  have hlu : equalAreaSide-1 ≤ u := by linarith
  have hlv : equalAreaSide-1 ≤ v := by linarith
  have huu : u ≤ 2-equalAreaSide := by linarith
  have hprod := mul_nonneg (sub_nonneg.mpr hlu) (sub_nonneg.mpr huu)
  have hmono := mul_nonneg (show 0 ≤ 1-u-v by linarith)
    (show 0 ≤ 1+v by linarith)
  nlinarith only [hprod,hmono,hd,ha13,ha17]

#print axioms asymmetricNormalCrossing
#print axioms actual_asymmetric_cut_normals_impossible
#print axioms square_diameter_cone_impossible
#print axioms coincident_apex_barycentric_impossible

end CurvedDudeney.Eta
