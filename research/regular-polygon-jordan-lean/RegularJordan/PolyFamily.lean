import RegularJordan.PolyConnector

/-!
# Simultaneously redraw all middle arcs without collisions

Each occurrence consists of its representative and its actual Euclidean
motion. Old middle traces are compact and meet the two endpoint disks
only at their designated ports. All requested nonintersections of moved
middle traces are preserved, including intersections between **two rigid
copies of the same representative**. Straight traces may be frozen.
-/

open Set Metric Schoenflies
noncomputable section

namespace CurvedJ3.PolyReplace

/-- Finite closed families admit open tubes separating every prescribed
pair, even if some of the other pairs are allowed to overlap. -/
theorem finite_conflict_tubes {E X : Type*} [Finite E] [TopologicalSpace X]
    [NormalSpace X] (A O : E → Set X) (conflict : E → E → Prop)
    (hclosed : ∀ e, IsClosed (A e)) (hO : ∀ e, IsOpen (O e))
    (hAO : ∀ e, A e ⊆ O e)
    (hsep : ∀ e f, conflict e f → Disjoint (A e) (A f)) :
    ∃ U : E → Set X, (∀ e, IsOpen (U e) ∧ A e ⊆ U e ∧ U e ⊆ O e) ∧
      ∀ e f, conflict e f → Disjoint (U e) (U f) := by
  classical
  have ex (e f : E) : ∃ U V : Set X, IsOpen U ∧ IsOpen V ∧ A e ⊆ U ∧ A f ⊆ V ∧
      (conflict e f → Disjoint U V) := by
    by_cases h : conflict e f
    · obtain ⟨U,V,hu,hv,he,hf,hd⟩ := normal_separation (hclosed e) (hclosed f) (hsep e f h)
      exact ⟨U,V,hu,hv,he,hf,fun _ => hd⟩
    · exact ⟨univ,univ,isOpen_univ,isOpen_univ,subset_univ _,subset_univ _,
        fun hf => False.elim (h hf)⟩
  choose U V hu hv hsub hsub' hdisj using ex
  let W := fun e => O e ∩ ((⋂ f, U e f) ∩ ⋂ f, V f e)
  refine ⟨W,?_,?_⟩
  · intro e
    refine ⟨(hO e).inter ((isOpen_iInter_of_finite fun f => hu e f).inter
      (isOpen_iInter_of_finite fun f => hv f e)),?_,inter_subset_left⟩
    intro x hx
    exact ⟨hAO e hx,mem_iInter.mpr fun f => hsub e f hx,mem_iInter.mpr fun f => hsub' f e hx⟩
  · intro e f h
    exact (hdisj e f h).mono (fun _ hx => mem_iInter.mp hx.2.1 f)
      (fun _ hx => mem_iInter.mp hx.2.2 e)

/-- The concrete old geometry of one trimmed representative; these
fields contain no information at all about its new polygonal path. -/
structure RoundMiddle where
  K : Set Plane
  compact : IsCompact K
  preconnected : IsPreconnected K
  a : Plane
  b : Plane
  p : Plane
  q : Plane
  r : ℝ
  s : ℝ
  r_pos : 0 < r
  s_pos : 0 < s
  separate : Disjoint (closedBall a r) (closedBall b s)
  p_mem : p ∈ K
  q_mem : q ∈ K
  p_sphere : dist p a = r
  q_sphere : dist q b = s
  only_p : ∀ x ∈ K, dist x a ≤ r → x = p
  only_q : ∀ x ∈ K, dist x b ≤ s → x = q

theorem RoundMiddle.p_ne_q (M : RoundMiddle) : M.p ≠ M.q := by
  rintro he
  exact Set.disjoint_left.mp M.separate M.p_sphere.le (he ▸ M.q_sphere.le)

theorem RoundMiddle.frozen_path (M : RoundMiddle) (hs : M.K = segment ℝ M.p M.q) :
    IsArcList [M.p,M.q] ∧ lastP M.p [M.q] = M.q ∧ poly [M.p,M.q] = M.K := by
  have hm := right_mem_segment ℝ M.p M.q
  exact ⟨⟨M.p_ne_q,by simpa only [poly_singleton] using inter_singleton_of_mem hm,trivial⟩,
    rfl,by rw [hs,poly_cons_cons,poly_singleton]; exact union_eq_self_of_subset_right (singleton_subset_iff.mpr hm)⟩

/-- The entire finite family of middle traces can be replaced at once:
one polygonal vertex list per representative, separate moved occurrences
when the real old traces were disjoint, and literal retention of straight
representatives. No unidentified choice of a path per placement. -/
theorem synchronous_middle_family {C E : Type*} [Finite E]
    (M : C → RoundMiddle) (cls : E → C) (g : E → Plane ≃ᵢ Plane)
    (allowed : E → Set Plane) (hopen : ∀ e, IsOpen (allowed e))
    (hfit : ∀ e, g e '' (M (cls e)).K ⊆ allowed e)
    (conflict : E → E → Prop)
    (hdisjoint : ∀ e f, conflict e f →
      Disjoint (g e '' (M (cls e)).K) (g f '' (M (cls f)).K)) :
    ∃ t : C → List Plane,
      (∀ c, let P := poly ((M c).p :: t c)
            IsArcList ((M c).p :: t c) ∧ lastP (M c).p (t c) = (M c).q ∧
            P ∩ closedBall (M c).a (M c).r = {(M c).p} ∧
            P ∩ closedBall (M c).b (M c).s = {(M c).q} ∧
            ((M c).K = segment ℝ (M c).p (M c).q → P = (M c).K)) ∧
      (∀ e, g e '' poly ((M (cls e)).p :: t (cls e)) ⊆ allowed e) ∧
      ∀ e f, conflict e f → Disjoint (g e '' poly ((M (cls e)).p :: t (cls e)))
        (g f '' poly ((M (cls f)).p :: t (cls f))) := by
  classical
  obtain ⟨U,hU,hconflict⟩ := finite_conflict_tubes (fun e => g e '' (M (cls e)).K)
    allowed conflict (fun e => ((M (cls e)).compact.image (g e).continuous).isClosed)
    hopen hfit hdisjoint
  have ex (c : C) : ∃ t : List Plane, IsArcList ((M c).p :: t) ∧
      lastP (M c).p t = (M c).q ∧
      poly ((M c).p :: t) ∩ closedBall (M c).a (M c).r = {(M c).p} ∧
      poly ((M c).p :: t) ∩ closedBall (M c).b (M c).s = {(M c).q} ∧
      ((M c).K = segment ℝ (M c).p (M c).q → poly ((M c).p :: t) = (M c).K) ∧
      ∀ e : {e : E // cls e = c}, g e.val '' poly ((M c).p :: t) ⊆ U e.val := by
    have fits (e : {e : E // cls e = c}) : g e.val '' (M c).K ⊆ U e.val := by
      simpa only [e.property] using (hU e.val).2.1
    by_cases l : (M c).K = segment ℝ (M c).p (M c).q
    · obtain ⟨hL,hl,hK⟩ := (M c).frozen_path l
      refine ⟨[(M c).q],hL,hl,?_,?_,fun _ => hK,fun e => hK ▸ fits e⟩
      · rw [hK]
        ext x
        constructor
        · intro h; exact (M c).only_p x h.1 h.2
        · rintro rfl; exact ⟨(M c).p_mem,(M c).p_sphere.le⟩
      · rw [hK]
        ext x
        constructor
        · intro h; exact (M c).only_q x h.1 h.2
        · rintro rfl; exact ⟨(M c).q_mem,(M c).q_sphere.le⟩
    · obtain ⟨t,hL,hl,hfits,hA,hB⟩ := synchronous_round_connector
        (fun e : {e : E // cls e = c} => g e.val) (fun e => U e.val)
        (fun e => (hU e.val).1) (M c).preconnected fits
        (M c).r_pos (M c).s_pos (M c).separate (M c).p_mem (M c).q_mem
        (M c).p_sphere (M c).q_sphere (M c).only_p (M c).only_q
      exact ⟨t,hL,hl,hA,hB,fun h => False.elim (l h),hfits⟩
  choose t hL hl hA hB hf hfits using ex
  have inside (e : E) : g e '' poly ((M (cls e)).p :: t (cls e)) ⊆ U e :=
    hfits (cls e) ⟨e,rfl⟩
  exact ⟨t,fun c => ⟨hL c,hl c,hA c,hB c,hf c⟩,
    fun e => (inside e).trans (hU e).2.2,
    fun e f h => (hconflict e f h).mono (inside e) (inside f)⟩

end CurvedJ3.PolyReplace

#print axioms CurvedJ3.PolyReplace.synchronous_middle_family
