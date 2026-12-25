import CurvedDudeney.Beta.RoundTwoFinite
import CurvedDudeney.Alpha.Extraction

/-!
# Maximal straight carriers on an arbitrary Jordan frontier

The carrier is the underlying set, so reverse parametrizations do not produce
two carriers. All conclusions refer to the actual ambient straight segments.
-/
set_option autoImplicit false
noncomputable section
namespace RegularPolygonJordan.Straight
open Set CurvedDudeney Function
open scoped Classical

def MaximalIn (C A : Set Plane) : Prop :=
  (∃ u v : Plane, u ≠ v ∧ A = segment ℝ u v) ∧ A ⊆ C ∧
  ∀ u v : Plane, A ⊆ segment ℝ u v → segment ℝ u v ⊆ C → segment ℝ u v = A

theorem extends_maximally {C : Set Plane} (hc : IsCompact C) {p q : Plane} (hn : p ≠ q)
    (hpq : segment ℝ p q ⊆ C) : ∃ A, MaximalIn C A ∧ segment ℝ p q ⊆ A := by
  obtain ⟨u,v,huv,hpq',hsub,hmax⟩ := Beta.maximal_segment_contains_extensions C hc p q hn hpq
  exact ⟨segment ℝ u v, ⟨⟨u,v,huv,rfl⟩,hsub,fun a b hs h =>
    subset_antisymm (hmax a b (hpq'.trans hs) h) hs⟩,hpq'⟩

theorem MaximalIn.convex {C A : Set Plane} (h : MaximalIn C A) : Convex ℝ A := by
  obtain ⟨u,v,_,rfl⟩ := h.1
  exact convex_segment _ _ _

/-- Two distinct straight maxima have at most one common point, even on a
nonrectifiable Jordan curve (in fact whenever the enclosing set is compact). -/
theorem MaximalIn.eq_of_shared {C A B : Set Plane} (hc : IsCompact C)
    (ha : MaximalIn C A) (hb : MaximalIn C B) {p q : Plane} (hpq : p ≠ q)
    (hp : p ∈ A) (hq : q ∈ A) (hp' : p ∈ B) (hq' : q ∈ B) : A = B := by
  have hs := ha.convex.segment_subset hp hq
  have ht := hb.convex.segment_subset hp' hq'
  obtain ⟨u,v,_,_,huv,hmax⟩ := Beta.maximal_segment_contains_extensions C hc p q hpq
    (hs.trans ha.2.1)
  have hA : A ⊆ segment ℝ u v := by
    obtain ⟨a,b,_,he⟩ := ha.1
    exact he.le.trans (hmax a b (hs.trans he.le) (he.ge.trans ha.2.1))
  have hB : B ⊆ segment ℝ u v := by
    obtain ⟨a,b,_,he⟩ := hb.1
    exact he.le.trans (hmax a b (ht.trans he.le) (he.ge.trans hb.2.1))
  exact (ha.2.2 u v hA huv).symm.trans (hb.2.2 u v hB huv)

theorem curve_compact {C : Set Plane} (h : IsJordanCurve C) : IsCompact C := by
  obtain ⟨f,hf,_,rfl⟩ := h
  exact isCompact_range hf

/-- In one compact chart there is a finite set detecting every subarc of
a specified diameter. We use a finite net of *parameters*, not arclength. -/
theorem arc_grid (a : Arc) (δ : ℝ) (hδ : 0 < δ) :
    ∃ M : Set Plane, M.Finite ∧ ∀ b : Arc, b.carrier ⊆ a.carrier →
      δ ≤ dist b.start b.finish → (b.carrier ∩ M).Nonempty := by
  obtain ⟨ε,hε,hu⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous a.continuous) δ hδ
  obtain ⟨T,hT,hcov⟩ := Metric.totallyBounded_iff.mp
    (isCompact_univ (X := ArcParameter)).totallyBounded (ε/4) (by positivity)
  refine ⟨a.point '' T,hT.image _,?_⟩
  intro b hba hsize
  obtain ⟨l,r,_,he⟩ := Beta.arc_interval_of_containment a b hba
  obtain ⟨s,hs,hs'⟩ := he.le (Beta.arcEnd_mem b false)
  obtain ⟨t,ht,ht'⟩ := he.le (Beta.arcEnd_mem b true)
  have hst : ε ≤ dist s t := by
    by_contra! H
    have hh := hu H
    change a.point s = b.start at hs'
    change a.point t = b.finish at ht'
    rw [hs',ht'] at hh
    exact (not_lt_of_ge hsize) hh
  have hw : ε ≤ (r : ℝ) - (l : ℝ) := by
    change ε ≤ dist (s : ℝ) (t : ℝ) at hst
    have hh : |(s : ℝ) - (t : ℝ)| ≤ (r : ℝ) - (l : ℝ) :=
      abs_le.mpr ⟨by linarith [show (t : ℝ) ≤ r from ht.2,show (l : ℝ) ≤ s from hs.1],
        by linarith [show (s : ℝ) ≤ r from hs.2,show (l : ℝ) ≤ t from ht.1]⟩
    exact (show ε ≤ |(s:ℝ) - (t:ℝ)| by simpa only [Real.dist_eq] using hst).trans hh
  let z : ArcParameter := ⟨((l:ℝ)+(r:ℝ))/2,
    ⟨by linarith [l.2.1,r.2.1],by linarith [l.2.2,r.2.2]⟩⟩
  have hz := hcov (Set.mem_univ z)
  simp only [mem_iUnion,Metric.mem_ball] at hz
  obtain ⟨q,hq,hd⟩ := hz
  change dist (z : ℝ) (q : ℝ) < ε/4 at hd
  rw [Real.dist_eq,abs_lt] at hd
  have hq' : q ∈ Set.Icc l r := by
    change (l : ℝ) ≤ (q : ℝ) ∧ (q : ℝ) ≤ (r : ℝ)
    change -(ε/4) < ((l : ℝ)+(r : ℝ))/2 - (q : ℝ) ∧
      ((l : ℝ)+(r : ℝ))/2 - (q : ℝ) < ε/4 at hd
    constructor <;> linarith
  exact ⟨a.point q,he.ge ⟨q,hq',rfl⟩,q,hq,rfl⟩

/-- A connected subset of a union of two closed sets which avoids their
overlap is all on one side. -/
theorem side_of_closed {A B W : Set Plane} (hA : IsClosed A) (hB : IsClosed B)
    (hW : IsConnected W) (hsub : W ⊆ A ∪ B) (hd : Disjoint W (A ∩ B)) :
    W ⊆ A ∨ W ⊆ B := by
  by_cases h : W ⊆ A
  · exact Or.inl h
  · right
    push_neg at h
    obtain ⟨x,hx,hxa⟩ := h
    intro y hy
    by_contra hyb
    obtain ⟨z,hz,ha,hb⟩ := isPreconnected_closed_iff.mp hW.isPreconnected A B
      hA hB hsub ⟨y,hy,(hsub hy).resolve_right hyb⟩ ⟨x,hx,(hsub hx).resolve_left hxa⟩
    exact disjoint_left.mp hd hz ⟨ha,hb⟩

/-- A finite grid intrinsic to a Jordan curve detects every subarc with
endpoint distance at least delta. This does not require the curve to have
finite length. -/
theorem circle_grid {C : Set Plane} (hC : IsJordanCurve C) (δ : ℝ) (hδ : 0 < δ) :
    ∃ M : Set Plane, M.Finite ∧ ∀ b : Arc, b.carrier ⊆ C →
      δ ≤ dist b.start b.finish → (b.carrier ∩ M).Nonempty := by
  obtain ⟨p,hp,q,hq,hpq⟩ := (Alpha.curve_infinite hC).nontrivial
  obtain ⟨A,B,hA,hB,hU,hI⟩ := (Alpha.jordanCurve_iff_upstream.mp hC).two_arcs hp hq hpq
  obtain ⟨a,ha,_,_⟩ := Alpha.arc_of_upstream hA
  obtain ⟨c,hc,_,_⟩ := Alpha.arc_of_upstream hB
  obtain ⟨M,hM,hm⟩ := arc_grid a δ hδ
  obtain ⟨N,hN,hn⟩ := arc_grid c δ hδ
  refine ⟨{p,q} ∪ (M ∪ N),(finite_insert _ (finite_singleton _)).union (hM.union hN),?_⟩
  intro b hsub hsize
  by_cases he : (b.carrier ∩ ({p,q} : Set Plane)).Nonempty
  · exact he.mono (inter_subset_inter_right _ subset_union_left)
  have hd : Disjoint b.carrier (A ∩ B) := by
    rw [hI,disjoint_iff_inter_eq_empty]
    exact not_nonempty_iff_eq_empty.mp he
  have hsub' := hsub.trans hU.ge
  rcases side_of_closed hA.isArc.isClosed hB.isArc.isClosed
    (Alpha.arc_upstream b).isArc.isConnected hsub' hd with h | h
  · obtain ⟨x,hx,hm'⟩ := hm b (h.trans ha.ge) hsize
    exact ⟨x,hx,Or.inr (Or.inl hm')⟩
  · obtain ⟨x,hx,hn'⟩ := hn b (h.trans hc.ge) hsize
    exact ⟨x,hx,Or.inr (Or.inr hn')⟩

/-- Long segments contain two distinct grid points: choose disjoint first
and last thirds of a segment. Uniform continuity of the whole circle now
yields a *global* finite-carrier result, not just finiteness within one
preassigned chart. -/
theorem long_contains_grid_pair {C : Set Plane} (hC : IsJordanCurve C)
    (δ : ℝ) (hδ : 0 < δ) : ∃ M : Set Plane, M.Finite ∧
      ∀ u v : Plane, segment ℝ u v ⊆ C → δ ≤ dist u v →
      ∃ p ∈ M, ∃ q ∈ M, p ∈ segment ℝ u v ∧ q ∈ segment ℝ u v ∧ p ≠ q := by
  obtain ⟨M,hM,hm⟩ := circle_grid hC (δ/3) (by positivity)
  refine ⟨M,hM,?_⟩
  intro u v hsub hd
  have huv : u ≠ v := by intro he; rw [he,dist_self] at hd; linarith
  let L : ℝ →ᵃ[ℝ] Plane := AffineMap.lineMap u v
  have hInj : Injective L := AffineMap.lineMap_injective ℝ huv
  have hseg {l r : ℝ} (hlr : l ≤ r) : segment ℝ (L l) (L r) = L '' Icc l r := by
    rw [← segment_eq_Icc hlr, image_segment]
  have hunit : segment ℝ u v = L '' Icc 0 1 := segment_eq_image_lineMap ℝ _ _
  have sub_seg {l r : ℝ} (hlr : l ≤ r) (hl : 0 ≤ l) (hr : r ≤ 1) :
      segment ℝ (L l) (L r) ⊆ segment ℝ u v := by
    rw [hseg hlr,hunit]; exact image_mono (Icc_subset_Icc hl hr)
  have small {l r : ℝ} (hlr : l < r) (hl : 0 ≤ l) (hr : r ≤ 1) (hstep : r-l=1/3) :
      (segment ℝ (L l) (L r) ∩ M).Nonempty := by
    let arc := Beta.segmentArc (L l) (L r) (hInj.ne hlr.ne)
    have hae : arc.carrier = segment ℝ (L l) (L r) := Beta.segmentArc_carrier _ _ _
    have hs : δ/3 ≤ dist arc.start arc.finish := by
      rw [show arc.start = L l from Beta.segmentArc_start _ _ _,
        show arc.finish = L r from Beta.segmentArc_finish _ _ _]
      rw [show dist (L l) (L r) = dist l r * dist u v from dist_lineMap_lineMap _ _ _ _,
        Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hlr.le)]
      rw [show -(l-r) = (1:ℝ)/3 by linarith]
      linarith
    exact (by rw [← hae]; exact hm arc (hae.le.trans ((sub_seg hlr.le hl hr).trans hsub)) hs)
  obtain ⟨p,hp,hpM⟩ := small (l:=0) (r:=1/3) (by norm_num) le_rfl (by norm_num) (by norm_num)
  obtain ⟨q,hq,hqM⟩ := small (l:=2/3) (r:=1) (by norm_num) (by norm_num) le_rfl (by norm_num)
  refine ⟨p,hpM,q,hqM,sub_seg (l:=0) (r:=1/3) (by norm_num) (by norm_num) (by norm_num) hp,
    sub_seg (l:=2/3) (r:=1) (by norm_num) (by norm_num) (by norm_num) hq,?_⟩
  rw [hseg (by norm_num : (0:ℝ) ≤ 1/3)] at hp
  rw [hseg (by norm_num : (2:ℝ)/3 ≤ 1)] at hq
  rintro rfl
  obtain ⟨s,hs,he⟩ := hp
  obtain ⟨t,ht,he'⟩ := hq
  have := hInj (he.trans he'.symm)
  linarith [hs.2,ht.1]

theorem finite_long_maximal {C : Set Plane} (hC : IsJordanCurve C) (δ : ℝ) (hδ : 0 < δ) :
    {A : Set Plane | MaximalIn C A ∧ ∃ u v, A = segment ℝ u v ∧ δ ≤ dist u v}.Finite := by
  obtain ⟨M,hM,hgrid⟩ := long_contains_grid_pair hC δ hδ
  let W := {A : Set Plane | MaximalIn C A ∧ ∃ u v, A = segment ℝ u v ∧ δ ≤ dist u v}
  have hpair (A : W) : ∃ p ∈ M, ∃ q ∈ M, p ∈ A.1 ∧ q ∈ A.1 ∧ p ≠ q := by
    obtain ⟨u,v,he,hd⟩ := A.2.2
    simpa only [← he] using hgrid u v (he.ge.trans A.2.1.2.1) hd
  choose p hp q hq hpa hqa hpq using hpair
  let key : W → ↥M × ↥M := fun A => (⟨p A,hp A⟩,⟨q A,hq A⟩)
  have hInj : Function.Injective key := by
    intro A D he
    have he1 : p A = p D := congrArg (fun z : ↥M × ↥M => (z.1 : Plane)) he
    have he2 : q A = q D := congrArg (fun z : ↥M × ↥M => (z.2 : Plane)) he
    exact Subtype.ext (A.2.1.eq_of_shared (curve_compact hC) D.2.1 (hpq A) (hpa A)
      (hqa A) (he1 ▸ hpa D) (he2 ▸ hqa D))
  letI : Finite ↥M := hM
  exact Finite.of_injective key hInj

#print axioms extends_maximally
#print axioms finite_long_maximal

/-- A positive subarc in a chart which contains its first endpoint contains
an entire initial parameter interval. -/
theorem chart_initial_interval (a b : Arc) (hba : b.carrier ⊆ a.carrier)
    (hp : a.start ∈ b.carrier) :
    ∃ t : ArcParameter, Beta.parameterZero < t ∧
      ∀ s : ArcParameter, s ≤ t → a.point s ∈ b.carrier := by
  obtain ⟨l,r,hlr,he⟩ := Beta.arc_interval_of_containment a b hba
  obtain ⟨v,hv,hv'⟩ := he.le hp
  have hz : v = Beta.parameterZero := a.injective hv'
  rw [hz] at hv
  have hl : l = Beta.parameterZero := le_antisymm hv.1 (Beta.parameterZero_le _)
  exact ⟨r,hl ▸ hlr, fun s hs => he.ge ⟨s,⟨hl ▸ Beta.parameterZero_le _,hs⟩,rfl⟩⟩

def HasArm (a : Arc) (A : Set Plane) : Prop :=
  ∃ b : Arc, b.carrier ⊆ A ∧ b.carrier ⊆ a.carrier ∧ a.start ∈ b.carrier

theorem same_chart_arms {C A D : Set Plane} (hc : IsCompact C)
    (hA : MaximalIn C A) (hD : MaximalIn C D) (a : Arc)
    (ha : HasArm a A) (hd : HasArm a D) : A = D := by
  obtain ⟨b,hs,hb,hp⟩ := ha
  obtain ⟨d,ht,hd,hq⟩ := hd
  obtain ⟨r,hr,hr'⟩ := chart_initial_interval a b hb hp
  obtain ⟨t,ht',ht''⟩ := chart_initial_interval a d hd hq
  have hh : a.start ≠ a.point (min r t) :=
    a.injective.ne (show Beta.parameterZero ≠ min r t from (lt_min hr ht').ne)
  exact hA.eq_of_shared hc hD hh (hs hp) (hs (hr' _ (min_le_left _ _)))
    (ht hq) (ht (ht'' _ (min_le_right _ _)))

theorem arc_subset_of_open_subset_closed (a : Arc) {K : Set Plane} (hK : IsClosed K)
    (h : a.carrier \ {a.start,a.finish} ⊆ K) : a.carrier ⊆ K := by
  have ha := Alpha.arc_upstream a
  have hc := closure_minimal h hK
  intro x hx
  by_cases hs : x = a.start
  · exact hs ▸ hc ha.left_mem_closure_diff
  by_cases he : x = a.finish
  · exact he ▸ hc ha.right_mem_closure_diff
  exact h ⟨hx,by simpa only [mem_insert_iff,mem_singleton_iff,not_or] using And.intro hs he⟩

/-- At most two distinct maximal straight carriers can contain any marked
point on a Jordan curve. The two choices are the actual two circle arms;
a topological local tangent is not assumed. -/
theorem maximal_at_embeds_bool {C : Set Plane} (hC : IsJordanCurve C) (p : Plane) :
    Nonempty (↥{A : Set Plane | MaximalIn C A ∧ p ∈ A} ↪ Bool) := by
  let W := {A : Set Plane | MaximalIn C A ∧ p ∈ A}
  by_cases hWC : p ∈ C
  · obtain ⟨u,hu,v,hv,huv⟩ := (Alpha.curve_infinite hC).nontrivial
    have hq : ∃ q ∈ C, p ≠ q := by
      by_cases hh : p = u
      · exact ⟨v,hv,hh ▸ huv⟩
      · exact ⟨u,hu,hh⟩
    obtain ⟨q,hq,hpq⟩ := hq
    obtain ⟨A,B,hA,hB,hU,hI⟩ := (Alpha.jordanCurve_iff_upstream.mp hC).two_arcs hWC hq hpq
    obtain ⟨a,ha,ha0,_⟩ := Alpha.arc_of_upstream hA
    obtain ⟨b,hb,hb0,_⟩ := Alpha.arc_of_upstream hB
    have hclass (S : W) : HasArm a S.1 ∨ HasArm b S.1 := by
      have hs := S.2.1
      have hp := S.2.2
      obtain ⟨v,w,hvw,he⟩ := hs.1
      have hnon : ∃ z ∈ S.1, p ≠ z := by
        by_cases h : p = v
        · exact ⟨w,he.ge (right_mem_segment ℝ v w),h ▸ hvw⟩
        · exact ⟨v,he.ge (left_mem_segment ℝ v w),h⟩
      have hz : ∃ z ∈ S.1, p ≠ z ∧ (q = z ∨ q ∉ S.1) := by
        by_cases h : q ∈ S.1
        · exact ⟨q,h,hpq,Or.inl rfl⟩
        · obtain ⟨z,hz,hpz⟩ := hnon
          exact ⟨z,hz,hpz,Or.inr h⟩
      obtain ⟨z,hz,hpz,hqz⟩ := hz
      let d := Beta.segmentArc p z hpz
      have hd : d.carrier ⊆ S.1 := by rw [show d.carrier = segment ℝ p z from
        Beta.segmentArc_carrier _ _ _]; exact hs.convex.segment_subset hp hz
      have hd0 : d.start = p := Beta.segmentArc_start _ _ _
      have hd1 : d.finish = z := Beta.segmentArc_finish _ _ _
      have hsub : d.carrier \ {d.start,d.finish} ⊆ A ∪ B :=
        sdiff_subset.trans (hd.trans (hs.2.1.trans hU.ge))
      have hmiss : Disjoint (d.carrier \ {d.start,d.finish}) (A ∩ B) := by
        rw [hI,disjoint_left]
        rintro x ⟨hx,hn⟩ (hxp | hxq)
        · exact hn (mem_insert_iff.mpr (Or.inl (hxp.trans hd0.symm)))
        · have hx' : x = q := mem_singleton_iff.mp hxq
          rcases hqz with h | h
          · exact hn (mem_insert_iff.mpr (Or.inr (mem_singleton_iff.mpr
              (hx'.trans (h.trans hd1.symm)))))
          · exact h (hx' ▸ hd hx)
      have hp' : p ∈ d.carrier := hd0 ▸ Beta.arcEnd_mem d false
      rcases side_of_closed hA.isArc.isClosed hB.isArc.isClosed (Alpha.arc_upstream d).isConnected_diff
        hsub hmiss with h | h
      · exact Or.inl ⟨d,hd,(arc_subset_of_open_subset_closed d hA.isArc.isClosed h).trans ha.ge,ha0 ▸ hp'⟩
      · exact Or.inr ⟨d,hd,(arc_subset_of_open_subset_closed d hB.isArc.isClosed h).trans hb.ge,hb0 ▸ hp'⟩
    let key : W → Bool := fun S => if HasArm a S.1 then true else false
    refine ⟨⟨key,?_⟩⟩
    intro S R he
    by_cases hS : HasArm a S.1 <;> by_cases hR : HasArm a R.1
    · exact Subtype.ext (same_chart_arms (curve_compact hC) S.2.1 R.2.1 a hS hR)
    · simp [key,hS,hR] at he
    · simp [key,hS,hR] at he
    · exact Subtype.ext (same_chart_arms (curve_compact hC) S.2.1 R.2.1 b
        ((hclass S).resolve_left hS) ((hclass R).resolve_left hR))
  · exact ⟨⟨fun S : W => (hWC (S.2.1.2.1 S.2.2)).elim,
      fun S _ _ => (hWC (S.2.1.2.1 S.2.2)).elim⟩⟩

theorem finite_marked_maximal {C : Set Plane} (hC : IsJordanCurve C)
    (M : Set Plane) (hM : M.Finite) :
    {A : Set Plane | MaximalIn C A ∧ (A ∩ M).Nonempty}.Finite := by
  have hat (p : Plane) : {A : Set Plane | MaximalIn C A ∧ p ∈ A}.Finite :=
    Finite.of_injective _ (maximal_at_embeds_bool hC p).some.injective
  refine (hM.biUnion (fun p _ => hat p)).subset ?_
  rintro A ⟨hA,p,hp,hpM⟩
  exact mem_iUnion₂.mpr ⟨p,hpM,hA,hp⟩

theorem diam_segment_eq (u v : Plane) : Metric.diam (segment ℝ u v) = dist u v := by
  have hc : IsCompact (segment ℝ u v) := by
    rw [segment_eq_image_lineMap]
    exact isCompact_Icc.image AffineMap.lineMap_continuous
  refine le_antisymm (Metric.diam_le_of_forall_dist_le (dist_nonneg _ _) ?_)
    (Metric.dist_le_diam_of_mem hc.isBounded (left_mem_segment _ _ _) (right_mem_segment _ _ _))
  rw [segment_eq_image_lineMap]
  rintro _ ⟨s,hs,rfl⟩ _ ⟨t,ht,rfl⟩
  rw [dist_lineMap_lineMap,Real.dist_eq]
  have hd : |s - t| ≤ 1 := abs_le.mpr ⟨by linarith [hs.1,ht.2],by linarith [hs.2,ht.1]⟩
  simpa using mul_le_mul_of_nonneg_right hd (dist_nonneg u v)

/-- Length selection is on the *whole finite family of owner circles*,
not per-circle length selection. A carrier can be selected only because a
different circle has a marked carrier of the same length. -/
theorem finite_selected_lengths {ι : Type*} [Finite ι] (C M : ι → Set Plane)
    (hC : ∀ i, IsJordanCurve (C i)) (hM : ∀ i, (M i).Finite) :
    ∃ L : Set ℝ, L.Finite ∧
      (∀ l, l ∈ L ↔ ∃ i, ∃ A, MaximalIn (C i) A ∧ (A ∩ M i).Nonempty ∧ Metric.diam A = l) ∧
      ∀ j, {A : Set Plane | MaximalIn (C j) A ∧ Metric.diam A ∈ L}.Finite := by
  let G (i : ι) := {A : Set Plane | MaximalIn (C i) A ∧ (A ∩ M i).Nonempty}
  let L := ⋃ i, Metric.diam '' G i
  have hL : L.Finite := finite_iUnion fun i => (finite_marked_maximal (hC i) _ (hM i)).image _
  have hm (l : ℝ) : l ∈ L ↔
      ∃ i, ∃ A, MaximalIn (C i) A ∧ (A ∩ M i).Nonempty ∧ Metric.diam A = l := by
    simp only [L,G,mem_iUnion,mem_image,mem_setOf_eq]
    constructor
    · rintro ⟨i,A,⟨ha,hb⟩,h⟩
      exact ⟨i,A,ha,hb,h⟩
    · rintro ⟨i,A,ha,hb,h⟩
      exact ⟨i,A,⟨ha,hb⟩,h⟩
  refine ⟨L,hL,hm,?_⟩
  intro j
  have hpos (l : ℝ) (hl : l ∈ L) : 0 < l := by
    obtain ⟨i,A,ha,_,rfl⟩ := (hm l).mp hl
    obtain ⟨u,v,hne,rfl⟩ := ha.1
    rw [diam_segment_eq]
    exact dist_pos.mpr hne
  refine (hL.biUnion (fun l hl => finite_long_maximal (hC j) l (hpos l hl))).subset ?_
  rintro A ⟨hA,hℓ⟩
  obtain ⟨u,v,_,he⟩ := hA.1
  exact mem_iUnion₂.mpr ⟨Metric.diam A,hℓ,hA,u,v,he,by rw [he,diam_segment_eq]⟩

#print axioms maximal_at_embeds_bool
#print axioms finite_selected_lengths

end RegularPolygonJordan.Straight

