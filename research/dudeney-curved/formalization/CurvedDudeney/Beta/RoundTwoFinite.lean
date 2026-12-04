import CurvedDudeney.Beta.RoundTwoLocal

set_option autoImplicit false
noncomputable section
namespace CurvedDudeney.Beta
open Set
open scoped BigOperators

/-- Uniformly separated points in a compact metric space form a finite
family, even when the indexing type has no given finite structure. -/
theorem finite_of_separated_points {X σ : Type*} [MetricSpace X]
    (K : Set X) (hK : IsCompact K) (f : σ → X) (hf : ∀ i, f i ∈ K)
    (δ : ℝ) (hδ : 0 < δ) (hsep : ∀ i j, i ≠ j → δ ≤ dist (f i) (f j)) :
    Finite σ := by
  classical
  obtain ⟨T,hT,hcov⟩ := Metric.totallyBounded_iff.mp hK.totallyBounded
    (δ/2) (by positivity)
  have hnear (i : σ) : ∃ x ∈ T, dist (f i) x < δ/2 := by
    have h := hcov (hf i)
    simp only [mem_iUnion,Metric.mem_ball] at h
    obtain ⟨x,hx,hd⟩ := h
    exact ⟨x,hx,hd⟩
  let g : σ → T := fun i => ⟨Classical.choose (hnear i),(Classical.choose_spec (hnear i)).1⟩
  have hd (i : σ) : dist (f i) (g i).val < δ/2 :=
    (Classical.choose_spec (hnear i)).2
  have hg : Function.Injective g := by
    intro i j he
    by_contra hn
    have ht := dist_triangle (f i) (g i).val (f j)
    have hi := hd i
    have hj := hd j
    rw [← he,dist_comm (f j)] at hj
    linarith [hsep i j hn]
  letI : Finite T := hT
  exact Finite.of_injective g hg

/-- In a compact parameter chart there are only finitely many disjoint
intervals with image diameter bounded below. The premise uses a witness
pair, so it applies to wild non-rectifiable gaps as well as segments. -/
theorem finite_large_interval_images {σ : Type*} (a : Arc)
    (lo hi : σ → ArcParameter)
    (hsep : ∀ i j, i ≠ j → hi i ≤ lo j ∨ hi j ≤ lo i)
    (δ : ℝ) (hδ : 0 < δ) :
    {i | ∃ s t : ArcParameter, lo i ≤ s ∧ s ≤ hi i ∧ lo i ≤ t ∧ t ≤ hi i ∧
      δ ≤ dist (a.point s) (a.point t)}.Finite := by
  let W := {i | ∃ s t : ArcParameter, lo i ≤ s ∧ s ≤ hi i ∧ lo i ≤ t ∧ t ≤ hi i ∧
      δ ≤ dist (a.point s) (a.point t)}
  obtain ⟨ε,hε,hUC⟩ := Metric.uniformContinuous_iff.mp (CompactSpace.uniformContinuous_of_continuous a.continuous) δ hδ
  have hwidth (i : W) : ε ≤ (hi i.val : ℝ) - (lo i.val : ℝ) := by
    obtain ⟨s,t,hsl,hsh,htl,hth,hd⟩ := i.property
    by_contra! hn
    have hdist : dist s t < ε := by
      change dist (s : ℝ) (t : ℝ) < ε
      rw [Real.dist_eq,abs_lt]
      change (lo i.val : ℝ) ≤ (s : ℝ) at hsl
      change (s : ℝ) ≤ (hi i.val : ℝ) at hsh
      change (lo i.val : ℝ) ≤ (t : ℝ) at htl
      change (t : ℝ) ≤ (hi i.val : ℝ) at hth
      constructor <;> linarith
    exact (not_lt_of_ge hd) (hUC hdist)
  have hsep' (i j : W) (hne : i ≠ j) :
      ε ≤ dist (lo i.val : ℝ) (lo j.val : ℝ) := by
    have hv : i.val ≠ j.val := fun h => hne (Subtype.ext h)
    rw [Real.dist_eq]
    rcases hsep i.val j.val hv with h | h
    · change (hi i.val : ℝ) ≤ (lo j.val : ℝ) at h
      exact le_trans (by linarith [hwidth i] : ε ≤ (lo j.val : ℝ)-(lo i.val : ℝ))
        (by simpa only [neg_sub] using neg_le_abs ((lo i.val : ℝ)-(lo j.val : ℝ)))
    · change (hi j.val : ℝ) ≤ (lo i.val : ℝ) at h
      exact le_trans (by linarith [hwidth j] : ε ≤ (lo i.val : ℝ)-(lo j.val : ℝ)) (le_abs_self _)
  change Finite W
  exact finite_of_separated_points (Icc (0 : ℝ) 1) isCompact_Icc
    (fun i : W => (lo i.val : ℝ)) (fun i => (lo i.val).property) ε hε hsep'

/-- At most two nondegenerate intervals with disjoint interiors can
contain a specified point. This is the finite exceptional-gap lemma
on a linear parameter chart, including endpoints. -/
theorem finite_intervals_at_mark {σ : Type*} (lo hi : σ → ℝ)
    (hproper : ∀ i, lo i < hi i)
    (hsep : ∀ i j, i ≠ j → hi i ≤ lo j ∨ hi j ≤ lo i) (x : ℝ) :
    {i | lo i ≤ x ∧ x ≤ hi i}.Finite := by
  classical
  let W := {i | lo i ≤ x ∧ x ≤ hi i}
  let f : W → Bool := fun i => if hi i.val = x then true else false
  have hf : Function.Injective f := by
    intro i j h
    apply Subtype.ext
    by_contra hn
    have hi₁ := i.property.1
    have hi₂ := i.property.2
    have hj₁ := j.property.1
    have hj₂ := j.property.2
    by_cases hei : hi i.val = x <;> by_cases hej : hi j.val = x
    · rcases hsep i.val j.val hn with hs | hs <;>
        linarith [hproper i.val,hproper j.val]
    · simp [f,hei,hej] at h
    · simp [f,hei,hej] at h
    · have hi' := lt_of_le_of_ne hi₂ (Ne.symm hei)
      have hj' := lt_of_le_of_ne hj₂ (Ne.symm hej)
      rcases hsep i.val j.val hn with hs | hs <;> linarith
  change Finite W
  exact Finite.of_injective f hf

theorem finite_exceptional_intervals {σ : Type*} (lo hi : σ → ℝ)
    (hproper : ∀ i, lo i < hi i)
    (hsep : ∀ i j, i ≠ j → hi i ≤ lo j ∨ hi j ≤ lo i)
    (M : Set ℝ) (hM : M.Finite) :
    {i | ∃ x ∈ M, lo i ≤ x ∧ x ≤ hi i}.Finite := by
  have h : (⋃ x ∈ M, {i | lo i ≤ x ∧ x ≤ hi i}).Finite :=
    hM.biUnion (fun x _ => finite_intervals_at_mark lo hi hproper hsep x)
  apply h.subset
  rintro i ⟨x,hx,hlo,hhi⟩
  exact mem_iUnion₂.mpr ⟨x,hx,hlo,hhi⟩

/-- Every finite set of states is eventually avoided by an injective ray. -/
theorem eventually_avoid_finite {σ : Type*} (f : ℕ → σ)
    (hf : Function.Injective f) (S : Set σ) (hS : S.Finite) :
    ∃ N : ℕ, ∀ n ≥ N, f n ∉ S := by
  classical
  have ht : (f ⁻¹' S).Finite := hS.preimage hf.injOn
  let N := ht.toFinset.sup id + 1
  refine ⟨N,?_⟩
  intro n hn h
  have hm : n ∈ ht.toFinset := ht.mem_toFinset.mpr h
  have hle : n ≤ ht.toFinset.sup id := Finset.le_sup (f := id) hm
  dsimp [N] at hn
  omega

theorem finite_states_over_points {D : Three} (S : Set (IntrinsicPoint D))
    (hS : S.Finite) : {s : State D | s.atPoint ∈ S}.Finite := by
  let W := {s : State D | s.atPoint ∈ S}
  let f : W → S × Bool := fun s => (⟨s.val.atPoint,s.property⟩,phaseBit s.val.next)
  have hf : Function.Injective f := by
    intro s t he
    apply Subtype.ext
    exact state_eq (congrArg (fun z => z.1.val) he)
      (phaseBit_injective (congrArg Prod.snd he))
  letI : Finite S := hS
  change Finite W
  exact Finite.of_injective f hf

theorem ray_eventually_avoids_points {D : Three} {I : Incidence D}
    {F : Skeleton I} (R : SimpleRay F) (S : Set (IntrinsicPoint D)) (hS : S.Finite) :
    ∃ N : ℕ, ∀ n ≥ N, (R.visit n).atPoint ∉ S :=
  eventually_avoid_finite R.visit R.injective _ (finite_states_over_points S hS)


/-- The canonical increasing affine reparametrization of a real subinterval
of an actual material chart. -/
def intervalParameter (l r : ArcParameter) (hlr : l < r)
    (t : ArcParameter) : ArcParameter :=
  ⟨(l : ℝ) + (t : ℝ) * ((r : ℝ) - (l : ℝ)), by
    have hl : (0 : ℝ) ≤ l.val := l.property.1
    have hr : r.val ≤ (1 : ℝ) := r.property.2
    have ht0 := t.property.1
    have ht1 := t.property.2
    have hd : 0 ≤ r.val - l.val := sub_nonneg.mpr hlr.le
    constructor
    · exact add_nonneg hl (mul_nonneg ht0 hd)
    · have hm := mul_le_mul_of_nonneg_right ht1 hd
      linarith⟩

theorem intervalParameter_strictMono (l r : ArcParameter) (h : l < r) :
    StrictMono (intervalParameter l r h) := by
  intro s t hst
  change (l : ℝ) + (s : ℝ) * ((r : ℝ) - (l : ℝ)) <
    (l : ℝ) + (t : ℝ) * ((r : ℝ) - (l : ℝ))
  have hst' : (s : ℝ) < (t : ℝ) := hst
  have hd : 0 < (r : ℝ) - (l : ℝ) := sub_pos.mpr h
  exact add_lt_add_left (mul_lt_mul_of_pos_right hst' hd) _

theorem intervalParameter_continuous (l r : ArcParameter) (h : l < r) :
    Continuous (intervalParameter l r h) := by
  apply Continuous.subtype_mk
  change Continuous (fun t : ArcParameter =>
    (l : ℝ) + (t : ℝ) * ((r : ℝ) - (l : ℝ)))
  fun_prop

theorem intervalParameter_range (l r : ArcParameter) (h : l < r) :
    Set.range (intervalParameter l r h) = Set.Icc l r := by
  have hd : 0 < (r : ℝ) - (l : ℝ) := sub_pos.mpr h
  ext x
  constructor
  · rintro ⟨t,rfl⟩
    change (l : ℝ) ≤ (l : ℝ) + (t : ℝ) * ((r : ℝ) - (l : ℝ)) ∧
      (l : ℝ) + (t : ℝ) * ((r : ℝ) - (l : ℝ)) ≤ (r : ℝ)
    have h0 := mul_nonneg t.property.1 hd.le
    have h1 := mul_le_mul_of_nonneg_right t.property.2 hd.le
    constructor <;> linarith
  · intro hx
    have hx0 : (l : ℝ) ≤ (x : ℝ) := hx.1
    have hx1 : (x : ℝ) ≤ (r : ℝ) := hx.2
    let t : ArcParameter := ⟨((x : ℝ) - (l : ℝ))/((r : ℝ) - (l : ℝ)),
      ⟨div_nonneg (sub_nonneg.mpr hx0) hd.le,
        (div_le_iff₀ hd).mpr (by linarith)⟩⟩
    refine ⟨t,Subtype.ext ?_⟩
    change (l : ℝ) + ((x : ℝ) - (l : ℝ))/((r : ℝ) - (l : ℝ)) *
      ((r : ℝ) - (l : ℝ)) = (x : ℝ)
    rw [div_mul_cancel₀ _ hd.ne']
    ring

/-- An actual closed subarc, with no additional geometric regularity. -/
def intervalSubarc (a : Arc) (l r : ArcParameter) (h : l < r) : Arc where
  point := a.point ∘ intervalParameter l r h
  continuous := a.continuous.comp (intervalParameter_continuous l r h)
  injective := a.injective.comp (intervalParameter_strictMono l r h).injective

theorem intervalSubarc_carrier (a : Arc) (l r : ArcParameter) (h : l < r) :
    (intervalSubarc a l r h).carrier = a.point '' Set.Icc l r := by
  change Set.range (a.point ∘ intervalParameter l r h) = _
  rw [Set.range_comp,intervalParameter_range]

theorem intervalSubarc_start (a : Arc) (l r : ArcParameter) (h : l < r) :
    (intervalSubarc a l r h).start = a.point l := by
  change a.point (intervalParameter l r h ⟨0,by constructor <;> norm_num⟩) = _
  congr 1
  apply Subtype.ext
  simp [intervalParameter]

theorem intervalSubarc_finish (a : Arc) (l r : ArcParameter) (h : l < r) :
    (intervalSubarc a l r h).finish = a.point r := by
  change a.point (intervalParameter l r h ⟨1,by constructor <;> norm_num⟩) = _
  congr 1
  apply Subtype.ext
  simp [intervalParameter]

theorem intervalSubarc_open (a : Arc) (l r : ArcParameter) (h : l < r) :
    arcOpen (intervalSubarc a l r h) = a.point '' Set.Ioo l r := by
  rw [arcOpen,intervalSubarc_carrier,intervalSubarc_start,intervalSubarc_finish]
  ext x
  constructor
  · rintro ⟨⟨t,ht,rfl⟩,hn⟩
    have htl : t ≠ l := by
      intro he
      apply hn
      rw [he]
      exact Or.inl rfl
    have htr : t ≠ r := by
      intro he
      apply hn
      rw [he]
      exact Or.inr rfl
    exact ⟨t,⟨lt_of_le_of_ne ht.1 htl.symm,lt_of_le_of_ne ht.2 htr⟩,rfl⟩
  · rintro ⟨t,ht,rfl⟩
    refine ⟨⟨t,⟨ht.1.le,ht.2.le⟩,rfl⟩,?_⟩
    intro hn
    change a.point t = a.point l ∨ a.point t = a.point r at hn
    rcases hn with he | he
    · exact (ne_of_gt ht.1) (a.injective he)
    · exact (ne_of_lt ht.2) (a.injective he)

/-- Subdivision on an intrinsic boundary retains the actual owner. -/
def intrinsicInterval {D : Three} (a : IntrinsicArc D) (l r : ArcParameter)
    (h : l < r) : IntrinsicArc D where
  owner := a.owner
  arc := intervalSubarc a.arc l r h
  boundary := by
    rw [intervalSubarc_carrier]
    rintro _ ⟨t,_,rfl⟩
    exact a.boundary ⟨t,rfl⟩

/-- A genuine bounded complementary gap, with both endpoints in the
support and no support inside. The endpoints determine the gap. -/
structure IntervalGap (K : Set ℝ) where
  lo : ℝ
  hi : ℝ
  proper : lo < hi
  lo_mem : lo ∈ K
  hi_mem : hi ∈ K
  empty_inside : ∀ x ∈ Set.Ioo lo hi, x ∉ K

theorem intervalGap_ext {K : Set ℝ} {g h : IntervalGap K}
    (hl : g.lo = h.lo) (hr : g.hi = h.hi) : g = h := by
  cases g
  cases h
  simp_all

theorem intervalGap_separate {K : Set ℝ} (g h : IntervalGap K) (hne : g ≠ h) :
    g.hi ≤ h.lo ∨ h.hi ≤ g.lo := by
  by_contra! hn
  have hl : g.lo = h.lo := by
    rcases lt_trichotomy g.lo h.lo with hlt | he | hgt
    · exact (g.empty_inside h.lo ⟨hlt,hn.1⟩ h.lo_mem).elim
    · exact he
    · exact (h.empty_inside g.lo ⟨hgt,hn.2⟩ g.lo_mem).elim
  have hr : g.hi = h.hi := by
    rcases lt_trichotomy g.hi h.hi with hlt | he | hgt
    · exact (h.empty_inside g.hi ⟨hn.1,hlt⟩ g.hi_mem).elim
    · exact he
    · exact (g.empty_inside h.hi ⟨hn.2,hgt⟩ h.hi_mem).elim
  exact hne (intervalGap_ext hl hr)

/-- Every point strictly between two support bounds, outside a compact
support, belongs to a genuine complementary gap. -/
theorem intervalGap_exists {K : Set ℝ} (hc : IsCompact K)
    {l r x : ℝ} (hl : l ∈ K) (hr : r ∈ K)
    (hlx : l < x) (hxr : x < r) (hx : x ∉ K) :
    ∃ g : IntervalGap K, x ∈ Set.Ioo g.lo g.hi := by
  obtain ⟨u,hu⟩ := (hc.inter_right (isClosed_Iic : IsClosed (Set.Iic x))).exists_isGreatest
    ⟨l,hl,hlx.le⟩
  obtain ⟨v,hv⟩ := (hc.inter_right (isClosed_Ici : IsClosed (Set.Ici x))).exists_isLeast
    ⟨r,hr,hxr.le⟩
  have hu' : u < x := lt_of_le_of_ne hu.1.2 (fun h => hx (h ▸ hu.1.1))
  have hv' : x < v := lt_of_le_of_ne hv.1.2 (fun h => hx (h.symm ▸ hv.1.1))
  refine ⟨⟨u,v,hu'.trans hv',hu.1.1,hv.1.1,?_⟩,⟨hu',hv'⟩⟩
  intro y hy hyK
  rcases le_total y x with hyx | hxy
  · exact (not_le_of_gt hy.1) (hu.2 ⟨hyK,hyx⟩)
  · exact (not_le_of_gt hy.2) (hv.2 ⟨hyK,hxy⟩)

theorem intervalGap_unique {K : Set ℝ} (g h : IntervalGap K) {x : ℝ}
    (hg : x ∈ Set.Ioo g.lo g.hi) (hh : x ∈ Set.Ioo h.lo h.hi) : g = h := by
  by_contra hn
  rcases intervalGap_separate g h hn with he | he
  · linarith [hg.2,hh.1]
  · linarith [hg.1,hh.2]

theorem intervalGap_exceptional_finite {K M : Set ℝ} (hM : M.Finite) :
    {g : IntervalGap K | ∃ x ∈ M, g.lo ≤ x ∧ x ≤ g.hi}.Finite :=
  finite_exceptional_intervals IntervalGap.lo IntervalGap.hi IntervalGap.proper
    intervalGap_separate M hM

/-- The endpoints of a real gap give an actual arc in a unit chart. -/
def gapSubarc (a : Arc) {K : Set ℝ} (hK : K ⊆ Set.Icc (0 : ℝ) 1)
    (g : IntervalGap K) : Arc :=
  intervalSubarc a ⟨g.lo,hK g.lo_mem⟩ ⟨g.hi,hK g.hi_mem⟩ g.proper

def gapEndpointDistance (a : Arc) {K : Set ℝ} (hK : K ⊆ Set.Icc (0 : ℝ) 1)
    (g : IntervalGap K) : ℝ :=
  dist (a.point ⟨g.lo,hK g.lo_mem⟩) (a.point ⟨g.hi,hK g.hi_mem⟩)

theorem gapEndpointDistance_pos (a : Arc) {K : Set ℝ}
    (hK : K ⊆ Set.Icc (0 : ℝ) 1) (g : IntervalGap K) :
    0 < gapEndpointDistance a hK g := by
  apply dist_pos.mpr
  intro he
  exact g.proper.ne (congrArg Subtype.val (a.injective he))

/-- Finite positive-size fibres for genuine complementary gaps, using
their actual endpoint distance. No rectifiable length is needed. -/
theorem intervalGap_size_finite (a : Arc) {K : Set ℝ}
    (hK : K ⊆ Set.Icc (0 : ℝ) 1) (δ : ℝ) :
    {g : IntervalGap K | gapEndpointDistance a hK g = δ}.Finite := by
  by_cases hd : 0 < δ
  · let lo : IntervalGap K → ArcParameter := fun g => ⟨g.lo,hK g.lo_mem⟩
    let hi : IntervalGap K → ArcParameter := fun g => ⟨g.hi,hK g.hi_mem⟩
    have hsep : ∀ g h, g ≠ h → hi g ≤ lo h ∨ hi h ≤ lo g :=
      intervalGap_separate
    apply (finite_large_interval_images a lo hi hsep δ hd).subset
    intro g hg
    change gapEndpointDistance a hK g = δ at hg
    exact ⟨lo g,hi g,le_rfl,g.proper.le,g.proper.le,le_rfl,le_of_eq hg.symm⟩
  · apply Set.finite_empty.subset
    intro g hg
    change gapEndpointDistance a hK g = δ at hg
    exact (hd (hg ▸ gapEndpointDistance_pos a hK g)).elim

/-- A conditional finite actual gap family: only ordinary transport
of endpoints and eventual reach of the finite exceptional set remain. -/
theorem intervalGap_finite_of_transport (a : Arc) {K M : Set ℝ}
    (hK : K ⊆ Set.Icc (0 : ℝ) 1) (hM : M.Finite)
    (advance : IntervalGap K → IntervalGap K)
    (hpres : ∀ g, ¬ (∃ x ∈ M, g.lo ≤ x ∧ x ≤ g.hi) →
      gapEndpointDistance a hK (advance g) = gapEndpointDistance a hK g)
    (hreach : ∀ g, ∃ n, ∃ x ∈ M,
      (walk advance g n).lo ≤ x ∧ x ≤ (walk advance g n).hi) :
    (Set.univ : Set (IntervalGap K)).Finite :=
  finite_gap_family advance (gapEndpointDistance a hK)
    {g | ∃ x ∈ M, g.lo ≤ x ∧ x ≤ g.hi}
    (intervalGap_exceptional_finite hM) (intervalGap_size_finite a hK) hpres hreach



/-- Actual material arcs and interval endpoints. The only edge matching
input is equality under the placements' prescribed rigid transport;
there is no freely chosen edge isometry. -/
structure MaterialIntervalInput (D : Three) (v e : ℕ) where
  arc : Fin v → IntrinsicArc D
  endpoint : Fin e → Bool → Fin v
  color : Fin e → Placement
  lo : Fin e → Bool → ArcParameter
  hi : Fin e → Bool → ArcParameter
  proper : ∀ k b, lo k b < hi k b
  distinctOwners : ∀ k, (arc (endpoint k false)).owner ≠ (arc (endpoint k true)).owner
  wholeMatch : ∀ k,
    ordinaryTransport D (color k) (arc (endpoint k false)).owner (arc (endpoint k true)).owner ''
      ((arc (endpoint k false)).arc.point '' Set.Icc (lo k false) (hi k false)) =
      (arc (endpoint k true)).arc.point '' Set.Icc (lo k true) (hi k true)

def MaterialIntervalInput.toMaterialGraph {D : Three} {v e : ℕ}
    (A : MaterialIntervalInput D v e) : MaterialGraph D where
  vertexCount := v
  edgeCount := e
  arc := A.arc
  endpoint := A.endpoint
  color := A.color
  attachment := fun k b => intervalSubarc (A.arc (A.endpoint k b)).arc
    (A.lo k b) (A.hi k b) (A.proper k b)
  attachmentContained := by
    intro k b
    rw [intervalSubarc_carrier]
    rintro _ ⟨t,_,rfl⟩
    exact ⟨t,rfl⟩
  transport := fun k => ordinaryTransport D (A.color k)
    (A.arc (A.endpoint k false)).owner (A.arc (A.endpoint k true)).owner
  actualTransport := by
    intro k p
    cases A.color k <;> simp [ordinaryTransport,placementMotion]
  distinctOwners := A.distinctOwners
  wholeMatch := by
    intro k
    rw [intervalSubarc_carrier,intervalSubarc_carrier]
    exact A.wholeMatch k

/-- Coordinate coverage gives the exact two physical partitions, rather
than a numerical coverage condition on their lengths. -/
theorem MaterialIntervalInput.twoPartitions_of_cover {D : Three} {v e : ℕ}
    (A : MaterialIntervalInput D v e)
    (hcover : ∀ (w : Fin v) (c : Placement) (t : ArcParameter),
      ∃ (k : Fin e) (b : Bool), A.color k = c ∧ A.endpoint k b = w ∧
        t ∈ Set.Icc (A.lo k b) (A.hi k b)) :
    ∀ w c, A.toMaterialGraph.colorUnion w c = (A.toMaterialGraph.arc w).arc.carrier := by
  intro w c
  ext x
  constructor
  · rintro ⟨k,b,_,hw,hx⟩
    have hm := A.toMaterialGraph.attachmentContained k b hx
    rw [hw] at hm
    exact hm
  · rintro ⟨t,rfl⟩
    obtain ⟨k,b,hc,hw,ht⟩ := hcover w c t
    refine ⟨k,b,hc,hw,?_⟩
    change (A.arc w).arc.point t ∈
      (intervalSubarc (A.arc (A.endpoint k b)).arc (A.lo k b) (A.hi k b) (A.proper k b)).carrier
    rw [intervalSubarc_carrier]
    exact ⟨t,ht,by rw [hw]⟩

/-- Interior-disjoint coordinate intervals give actual attachment
interior disjointness by injectivity of the original arc. -/
theorem MaterialIntervalInput.partitionDisjoint_of_order {D : Three} {v e : ℕ}
    (A : MaterialIntervalInput D v e)
    (hsep : ∀ (k j : Fin e) (b d : Bool), (k,b) ≠ (j,d) →
      A.color k = A.color j → A.endpoint k b = A.endpoint j d →
      A.hi k b ≤ A.lo j d ∨ A.hi j d ≤ A.lo k b) :
    ∀ k j b d, (k,b) ≠ (j,d) →
      A.toMaterialGraph.color k = A.toMaterialGraph.color j →
      A.toMaterialGraph.endpoint k b = A.toMaterialGraph.endpoint j d →
      Disjoint (arcOpen (A.toMaterialGraph.attachment k b))
        (A.toMaterialGraph.attachment j d).carrier := by
  intro k j b d hne hc hw
  apply Set.disjoint_left.mpr
  intro x hx hy
  change x ∈ arcOpen (intervalSubarc (A.arc (A.endpoint k b)).arc
    (A.lo k b) (A.hi k b) (A.proper k b)) at hx
  change x ∈ (intervalSubarc (A.arc (A.endpoint j d)).arc
    (A.lo j d) (A.hi j d) (A.proper j d)).carrier at hy
  rw [intervalSubarc_open] at hx
  rw [intervalSubarc_carrier] at hy
  obtain ⟨s,hs,he⟩ := hx
  obtain ⟨t,ht,hf⟩ := hy
  change A.endpoint k b = A.endpoint j d at hw
  rw [← hw] at hf
  have heq : s = t := (A.arc (A.endpoint k b)).arc.injective (he.trans hf.symm)
  subst t
  rcases hsep k j b d hne hc hw with h | h
  · exact (not_lt_of_ge (h.trans ht.1)) hs.2
  · exact (not_lt_of_ge (ht.2.trans h)) hs.1



/-- An arbitrary actual subarc in an arc chart occupies a closed parameter
interval, irrespective of the chosen orientation of its own parameter. -/
theorem arc_interval_of_containment (a b : Arc) (hsub : b.carrier ⊆ a.carrier) :
    ∃ l r : ArcParameter, l < r ∧ b.carrier = a.point '' Set.Icc l r := by
  let g := parameterMap a b.point hsub
  obtain ⟨l,r,hlr,hrange⟩ := parameter_range_interval g
    (parameterMap_continuous a b.point hsub b.continuous)
    (parameterMap_injective a b.point hsub b.injective)
  refine ⟨l,r,hlr,?_⟩
  change Set.range b.point = a.point '' Set.Icc l r
  rw [← hrange,← Set.range_comp]
  congr 1
  funext t
  exact (parameterMap_actual a b.point hsub t).symm

/-- In any one actual compact boundary chart the distinct maximal straight
carriers of length at least delta form a finite family. Positive overlap
uniqueness proves the interval separation; it is not a premise. -/
theorem finite_long_maximal_in_chart {D : Three} {σ : Type*}
    (a : IntrinsicArc D) (A : σ → IntrinsicArc D)
    (hmax : ∀ i, MaximalStraight (A i))
    (howner : ∀ i, (A i).owner = a.owner)
    (hcontain : ∀ i, (A i).arc.carrier ⊆ a.arc.carrier)
    (hkey : ∀ i j, (A i).arc.carrier = (A j).arc.carrier → i = j)
    (δ : ℝ) (hδ : 0 < δ)
    (hsize : ∀ i, δ ≤ dist (A i).arc.start (A i).arc.finish) :
    (Set.univ : Set σ).Finite := by
  classical
  have hinterval (i : σ) : ∃ l r : ArcParameter, l < r ∧
      (A i).arc.carrier = a.arc.point '' Set.Icc l r :=
    arc_interval_of_containment a.arc (A i).arc (hcontain i)
  choose lo hi hproper heq using hinterval
  have hsep (i j : σ) (hne : i ≠ j) : hi i ≤ lo j ∨ hi j ≤ lo i := by
    by_contra! hn
    let s := max (lo i) (lo j)
    let t := min (hi i) (hi j)
    have hst : s < t := lt_min
      (max_lt_iff.mpr ⟨hproper i,hn.1⟩)
      (max_lt_iff.mpr ⟨hn.2,hproper j⟩)
    have hsi : s ∈ Set.Icc (lo i) (hi i) :=
      ⟨le_max_left _ _,hst.le.trans (min_le_left _ _)⟩
    have hsj : s ∈ Set.Icc (lo j) (hi j) :=
      ⟨le_max_right _ _,hst.le.trans (min_le_right _ _)⟩
    have hti : t ∈ Set.Icc (lo i) (hi i) :=
      ⟨(le_max_left _ _).trans hst.le,min_le_left _ _⟩
    have htj : t ∈ Set.Icc (lo j) (hi j) :=
      ⟨(le_max_right _ _).trans hst.le,min_le_right _ _⟩
    have hsi' : a.arc.point s ∈ (A i).arc.carrier := by
      rw [heq i]; exact ⟨s,hsi,rfl⟩
    have hti' : a.arc.point t ∈ (A i).arc.carrier := by
      rw [heq i]; exact ⟨t,hti,rfl⟩
    have hsj' : a.arc.point s ∈ (A j).arc.carrier := by
      rw [heq j]; exact ⟨s,hsj,rfl⟩
    have htj' : a.arc.point t ∈ (A j).arc.carrier := by
      rw [heq j]; exact ⟨t,htj,rfl⟩
    have hm := maximalStraight_same_of_overlap (hmax i) (hmax j)
      ((howner i).trans (howner j).symm) (a.arc.point s) (a.arc.point t)
      (a.arc.injective.ne hst.ne) hsi' hti' hsj' htj'
    exact hne (hkey i j hm.2)
  apply (finite_large_interval_images a.arc lo hi hsep δ hδ).subset
  intro i _
  have hs : (A i).arc.start ∈ (A i).arc.carrier := arcEnd_mem (A i).arc false
  have ht : (A i).arc.finish ∈ (A i).arc.carrier := arcEnd_mem (A i).arc true
  rw [heq i] at hs ht
  obtain ⟨s,hs,hse⟩ := hs
  obtain ⟨t,ht,hte⟩ := ht
  refine ⟨s,t,hs.1,hs.2,ht.1,ht.2,?_⟩
  rw [hse,hte]
  exact hsize i


end CurvedDudeney.Beta
