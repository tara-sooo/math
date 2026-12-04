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
    exact h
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
  obtain ⟨ε,hε,hUC⟩ := Metric.uniformContinuous_iff.mp a.continuous.uniformContinuous δ hδ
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
  have hle : n ≤ ht.toFinset.sup id := Finset.le_sup hm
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

end CurvedDudeney.Beta
