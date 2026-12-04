import CurvedDudeney.RoundTwo

set_option autoImplicit false
noncomputable section
namespace CurvedDudeney.Zeta

/-- The outward ray at an intrinsic slot, computed from the actual two
placed endpoints. No orientation of an artificial polygon is assumed. -/
def slotRay {D : Three} {G : RetainedDiagram D} (e : Occurrence G) (b : Bool) : Plane :=
  G.placedVertex e.1 e.2 (!b) - G.placedVertex e.1 e.2 b

theorem slotRay_nonzero {D : Three} {G : RetainedDiagram D}
    (e : Occurrence G) (b : Bool) : slotRay e b ≠ 0 := by
  rcases e with ⟨c,e⟩
  intro h
  have h' := sub_eq_zero.mp h
  cases c <;> cases b
  · exact G.nonzero e (by simpa only [Bool.not_false, (G.coordinates e true).1,
      (G.coordinates e false).1] using h'.symm)
  · exact G.nonzero e (by simpa only [Bool.not_true, (G.coordinates e false).1,
      (G.coordinates e true).1] using h')
  · apply G.nonzero e
    apply (D.motion (G.owner e)).injective
    simpa only [Bool.not_false, (G.coordinates e true).2,
      (G.coordinates e false).2] using h'.symm
  · apply G.nonzero e
    apply (D.motion (G.owner e)).injective
    simpa only [Bool.not_true, (G.coordinates e false).2,
      (G.coordinates e true).2] using h'

theorem slotRay_otherEnd {D : Three} {G : RetainedDiagram D}
    (e : Occurrence G) (b : Bool) : slotRay e (!b) = -slotRay e b := by
  cases b <;> simp [slotRay, neg_sub]

theorem slotRay_overlap {D : Three} {G : RetainedDiagram D} (O : Overlap G)
    (e : Occurrence G) (b : Bool) (h : O.twin e ≠ e) :
    slotRay (O.twin e) (if O.flip e then !b else b) = slotRay e b := by
  unfold slotRay
  rw [O.coords e (!b) h, O.coords e b h]
  cases hflip : O.flip e <;> cases b <;> simp [hflip]

theorem motion_sub {D : Three} (i : Fin 3) (v w : Plane) :
    (D.motion i).toRealLinearIsometryEquiv (v-w) = D.motion i v - D.motion i w := by
  rw [map_sub]
  simp only [IsometryEquiv.toRealLinearIsometryEquiv_apply]
  abel

theorem slotRay_congruence {D : Three} {G : RetainedDiagram D}
    (e : Fin G.edgeCount) (b : Bool) :
    slotRay (G := G) (.target,e) b =
      (D.motion (G.owner e)).toRealLinearIsometryEquiv (slotRay (G := G) (.source,e) b) := by
  simp only [slotRay, (G.coordinates e (!b)).1, (G.coordinates e b).1,
    (G.coordinates e (!b)).2, (G.coordinates e b).2, motion_sub]

/-- A path step preserves the vector length and transports the actual ray,
with inverse motion on target-to-source steps. -/
theorem pathRay_step {D : Three} {G : RetainedDiagram D} {O : Overlap G}
    (P : EdgePath O) (j : ℕ) (b : Bool) (hj : j < P.length) :
    slotRay (P.edge (j+1)) (P.bit (j+1) b) =
      if j % 2 = 0 then
        if (P.edge j).1 = .source then
          (D.motion (G.owner (P.edge j).2)).toRealLinearIsometryEquiv
            (slotRay (P.edge j) (P.bit j b))
        else
          (D.motion (G.owner (P.edge j).2)).toRealLinearIsometryEquiv.symm
            (slotRay (P.edge j) (P.bit j b))
      else slotRay (P.edge j) (P.bit j b) := by
  by_cases he : j % 2 = 0
  · rw [P.step j hj, P.bitStep j b hj, if_pos he, if_pos he, if_pos he]
    rcases h : P.edge j with ⟨c,e⟩
    cases c
    · simpa [congruent, Placement.other] using slotRay_congruence (G := G) e (P.bit j b)
    · simp only [congruent, Placement.other, Prod.mk.1, Prod.mk.2]
      have ht := slotRay_congruence (G := G) e (P.bit j b)
      rw [ht, LinearIsometryEquiv.symm_apply_apply]
  · rw [P.step j hj, P.bitStep j b hj, if_neg he, if_neg he, if_neg he]
    exact slotRay_overlap O (P.edge j) (P.bit j b)
      (P.interiorNotLeaf j (by omega) hj)

/-- Exact scalar lift of a nonzero Euclidean direction. -/
def planeComplex (v : Plane) : ℂ := Complex.orthonormalBasisOneI.repr.symm v

def physicalPhase (v : Plane) : ℝ := (planeComplex v).arg / Real.pi

theorem planeComplex_re (v : Plane) : (planeComplex v).re = v 0 := by
  simp [planeComplex, Complex.orthonormalBasisOneI_repr_symm_apply, Complex.mul_re]

theorem planeComplex_im (v : Plane) : (planeComplex v).im = v 1 := by
  simp [planeComplex, Complex.orthonormalBasisOneI_repr_symm_apply, Complex.mul_im]

theorem planeComplex_norm (v : Plane) : ‖planeComplex v‖ = ‖v‖ :=
  Complex.orthonormalBasisOneI.repr.symm.norm_map v

theorem physicalPhase_coordinates (v : Plane) :
    v 0 = ‖v‖ * Real.cos (physicalPhase v * Real.pi) ∧
    v 1 = ‖v‖ * Real.sin (physicalPhase v * Real.pi) := by
  have h : physicalPhase v * Real.pi = (planeComplex v).arg := by
    unfold physicalPhase
    exact div_mul_cancel₀ _ Real.pi_ne_zero
  rw [h, ← planeComplex_norm v, ← planeComplex_re v, ← planeComplex_im v]
  exact ⟨(Complex.norm_mul_cos_arg _).symm, (Complex.norm_mul_sin_arg _).symm⟩

/-- Equality of unit directions is exactly equality modulo full turns. -/
def FullTurn (x y : ℝ) : Prop := ∃ k : ℤ, y = x + 2 * (k : ℝ)

theorem fullTurn_of_trig (x y : ℝ)
    (hc : Real.cos (x * Real.pi) = Real.cos (y * Real.pi))
    (hs : Real.sin (x * Real.pi) = Real.sin (y * Real.pi)) : FullTurn x y := by
  have h : Real.cos ((y-x) * Real.pi) = 1 := by
    rw [sub_mul, Real.cos_sub, ← hc, ← hs]
    nlinarith [Real.sin_sq_add_cos_sq (x * Real.pi)]
  obtain ⟨k,hk⟩ := (Real.cos_eq_one_iff _).mp h
  refine ⟨k, ?_⟩
  have he : (y - x - 2 * (k : ℝ)) * Real.pi = 0 := by nlinarith only [hk]
  rcases mul_eq_zero.mp he with he | he
  · linarith
  · exact (Real.pi_ne_zero he).elim

theorem physicalPhase_neg (v : Plane) (hv : v ≠ 0) :
    FullTurn (physicalPhase v + 1) (physicalPhase (-v)) := by
  obtain ⟨hx,hy⟩ := physicalPhase_coordinates v
  obtain ⟨hx',hy'⟩ := physicalPhase_coordinates (-v)
  simp only [norm_neg, PiLp.neg_apply] at hx' hy'
  apply fullTurn_of_trig
  · rw [add_mul, one_mul, Real.cos_add_pi]
    apply mul_left_cancel₀ (norm_ne_zero_iff.mpr hv)
    linarith only [hx,hx']
  · rw [add_mul, one_mul, Real.sin_add_pi]
    apply mul_left_cancel₀ (norm_ne_zero_iff.mpr hv)
    linarith only [hy,hy']

theorem FullTurn.rational {x y : ℝ} (h : FullTurn x y) (hx : RationalPhase x) :
    RationalPhase y := by
  obtain ⟨k,hk⟩ := h
  obtain ⟨q,hq⟩ := hx
  refine ⟨q + 2 * (k : ℚ), ?_⟩
  rw [hk,hq]
  push_cast
  ring

theorem physicalPhase_direction (v : Plane) (h : RationalPhase (physicalPhase v)) :
    KDirection realCyclotomic v := by
  obtain ⟨q,hq⟩ := h
  obtain ⟨hx,hy⟩ := physicalPhase_coordinates v
  rw [hq] at hx hy
  let w : Plane := Real.cos ((q : ℝ) * Real.pi) • unitVec 0 +
    Real.sin ((q : ℝ) * Real.pi) • unitVec 1
  have wx : w 0 = Real.cos ((q : ℝ) * Real.pi) := by simp [w, unitVec]
  have wy : w 1 = Real.sin ((q : ℝ) * Real.pi) := by simp [w, unitVec]
  refine ⟨‖v‖, w, ?_, ?_, ?_⟩
  · ext j
    fin_cases j
    · simpa [wx] using hx
    · simpa [wy] using hy
  · intro he
    have h0 : w 0 = 0 := by rw [he]; rfl
    have h1 : w 1 = 0 := by rw [he]; rfl
    rw [wx] at h0
    rw [wy] at h1
    nlinarith [Real.sin_sq_add_cos_sq ((q : ℝ) * Real.pi)]
  · intro j
    fin_cases j
    · change w 0 ∈ realCyclotomic
      rw [wx]
      exact cos_rat_pi_mem q
    · change w 1 ∈ realCyclotomic
      rw [wy]
      exact sin_rat_pi_mem q

/-- Exterior physical directions are in the cyclotomic field directly
from their row equations. This does not require phase/event data. -/
theorem exterior_direction {c : Placement} {r : ℕ} {v w : Plane}
    (hv : OnExteriorRow c r v) (hw : OnExteriorRow c r w) :
    KDirection realCyclotomic (w-v) := by
  let K := realCyclotomic
  have hdir (a b : ℝ) (ha : a ∈ K) (hb : b ∈ K) (hn : a ≠ 0 ∨ b ≠ 0)
      (t : ℝ) (h0 : (w-v) 0 = t*a) (h1 : (w-v) 1 = t*b) :
      KDirection K (w-v) := by
    let u : Plane := a • unitVec 0 + b • unitVec 1
    have u0 : u 0 = a := by simp [u, unitVec]
    have u1 : u 1 = b := by simp [u, unitVec]
    refine ⟨t,u,?_,?_,?_⟩
    · ext j
      fin_cases j
      · simpa [u0] using h0
      · simpa [u1] using h1
    · intro he
      have z0 : u 0 = 0 := by rw [he]; rfl
      have z1 : u 1 = 0 := by rw [he]; rfl
      rw [u0] at z0
      rw [u1] at z1
      exact hn.elim (fun h => h z0) (fun h => h z1)
    · intro j
      fin_cases j
      · change u 0 ∈ K
        rwa [u0]
      · change u 1 ∈ K
        rwa [u1]
  cases c
  · rcases hv.2 with ⟨hr,hv⟩ | ⟨hr,hv⟩ | ⟨hr,hv⟩
    · subst r
      have hw' : w 1 = 0 := by simpa using hw.2
      exact hdir 1 0 (by simp [K]) (by simp [K]) (Or.inl one_ne_zero)
        ((w-v) 0) (by ring) (by simp [hv,hw'])
    · subst r
      have hw' : w 1 = Real.sqrt 3 * (2 - w 0) := by simpa using hw.2
      apply hdir 1 (-Real.sqrt 3) (by simp [K]) (K.neg_mem sqrt_three_mem_realCyclotomic)
        (Or.inl one_ne_zero) ((w-v) 0)
      · ring
      · simp only [PiLp.sub_apply]
        nlinarith only [hv,hw']
    · subst r
      have hw' : w 1 = Real.sqrt 3 * w 0 := by simpa using hw.2
      apply hdir 1 (Real.sqrt 3) (by simp [K]) sqrt_three_mem_realCyclotomic
        (Or.inl one_ne_zero) ((w-v) 0)
      · ring
      · simp only [PiLp.sub_apply]
        nlinarith only [hv,hw']
  · rcases hv.2 with ⟨hr,hv⟩ | ⟨hr,hv⟩ | ⟨hr,hv⟩ | ⟨hr,hv⟩
    · subst r
      have hw' : w 1 = 0 := by simpa using hw.2
      exact hdir 1 0 (by simp [K]) (by simp [K]) (Or.inl one_ne_zero)
        ((w-v) 0) (by ring) (by simp [hv,hw'])
    · subst r
      have hw' : w 0 = equalAreaSide := by simpa using hw.2
      exact hdir 0 1 (by simp [K]) (by simp [K]) (Or.inr one_ne_zero)
        ((w-v) 1) (by simp [hv,hw']) (by ring)
    · subst r
      have hw' : w 1 = equalAreaSide := by simpa using hw.2
      exact hdir 1 0 (by simp [K]) (by simp [K]) (Or.inl one_ne_zero)
        ((w-v) 0) (by ring) (by simp [hv,hw'])
    · subst r
      have hw' : w 0 = 0 := by simpa using hw.2
      exact hdir 0 1 (by simp [K]) (by simp [K]) (Or.inr one_ne_zero)
        ((w-v) 1) (by simp [hv,hw']) (by ring)


/-- The actual model generator determines the grouping from the physical
row labels, not from an arbitrary partition of leaves. -/
def RowGroup (e : Leaf) : Prop :=
  (e.group = 0 ∧ e.row < 3 ∧ e.positive = true) ∨
  (e.group = 1 ∧ 3 ≤ e.row ∧ e.row < 7 ∧ e.positive = true) ∨
  (7 ≤ e.row ∧ e.group = e.row - 5)

private theorem zipIdx_bounds {α : Type} (xs : List α) (n : ℕ)
    (a : α) (i : ℕ) (h : (a,i) ∈ xs.zipIdx n) :
    a ∈ xs ∧ n ≤ i ∧ i < n + xs.length := by
  induction xs generalizing n with
  | nil => simp at h
  | cons x xs ih =>
    simp only [List.zipIdx_cons, List.mem_cons] at h
    rcases h with h | h
    · cases h
      simp
    · obtain ⟨ha,hl,hu⟩ := ih (n+1) h
      exact ⟨by simp [ha], by omega, by simp only [List.length_cons]; omega⟩

private theorem tuples_length {α : Type} (alphabet : List α) (n : ℕ)
    (xs : List α) (h : xs ∈ Delta.tuples alphabet n) : xs.length = n := by
  induction n generalizing xs with
  | zero => simpa [Delta.tuples] using h
  | succ n ih =>
    simp only [Delta.tuples, List.mem_flatMap, List.mem_map] at h
    obtain ⟨a,_,ys,hy,rfl⟩ := h
    simp [ih ys hy]

private theorem profile_rows {tri : Bool} {p : Delta.Profile}
    (P : ProfileInput tri p) (s : Delta.ExteriorSite) (hs : s ∈ p.sites) :
    if tri then s.row < 3 else 3 ≤ s.row ∧ s.row < 7 := by
  have hw := (List.mem_filter.mp P.wordMem).1
  have hl := tuples_length _ _ _ hw
  rw [P.profileEq] at hs
  simp only [Delta.exteriorSites, List.mem_flatMap] at hs
  obtain ⟨⟨w,i⟩,hi,hs⟩ := hs
  have hb := (zipIdx_bounds P.word 0 w i hi).2.2
  simp only [zero_add] at hb
  cases tri <;>
    simp only [Bool.false_eq_true, if_false, if_true] at hs hl ⊢
  · rcases List.mem_cons.mp hs with hs | hs
    · rw [hs]
      simp only
      omega
    · obtain ⟨a,_,ha⟩ := List.mem_map.mp hs
      rw [← ha]
      simp only
      omega
  · rcases List.mem_cons.mp hs with hs | hs
    · rw [hs]
      simp only
      omega
    · obtain ⟨a,_,ha⟩ := List.mem_map.mp hs
      rw [← ha]
      simp only
      omega

private theorem baseProfile_groups {tri : Bool} {p : Delta.Profile}
    (P : ProfileInput tri p) (f : ℕ) :
    ∀ e ∈ (Delta.baseProfile tri p f).leaves, RowGroup e := by
  intro e he
  change e ∈ (p.sites.zipIdx).map _ at he
  obtain ⟨⟨s,i⟩,hi,rfl⟩ := List.mem_map.mp he
  have hs := profile_rows P s (zipIdx_bounds p.sites 0 s i hi).1
  cases tri <;> simp [RowGroup] at hs ⊢ <;> omega

private theorem planBase_groups {t s : Delta.Profile}
    (T : ProfileInput true t) (S : ProfileInput false s) (ft fs : ℕ) :
    ∀ e ∈ (Delta.planBase t s ft fs).leaves, RowGroup e := by
  intro e he
  change e ∈ (Delta.baseProfile true t ft).leaves ++
    (Delta.baseProfile false s fs).leaves.map _ at he
  rcases List.mem_append.mp he with ht | hs
  · exact baseProfile_groups T ft e ht
  · obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hs
    exact baseProfile_groups S fs a ha

private theorem endpoint_leaves {p q : Delta.PartialModel} {tri : Bool}
    {ps : List ℕ} {i : ℕ} (h : Delta.EndpointChoice p tri ps i q) :
    q.leaves = p.leaves := by
  cases h <;> rfl

private theorem runLeaves_groups (row : ℕ) (hr : 7 ≤ row)
    (positive : Bool) (xs : List ℕ) :
    ∀ e ∈ Delta.runLeaves row positive xs, RowGroup e := by
  intro e he
  unfold Delta.runLeaves at he
  obtain ⟨⟨a,b⟩,_,rfl⟩ := List.mem_map.mp he
  exact Or.inr (Or.inr ⟨hr,rfl⟩)

private theorem runChoice_groups {row : ℕ} {p q : Delta.PartialModel} {ps : List ℕ}
    (h : Delta.RunChoice row p ps q) (hr : 7 ≤ row)
    (hp : ∀ e ∈ p.leaves, RowGroup e) :
    ∀ e ∈ q.leaves, RowGroup e := by
  cases h with
  | mk a b p₁ p₂ plus minus ha hb hab pattern =>
    intro e he
    change e ∈ p₂.leaves ++ Delta.runLeaves row true (a :: plus ++ [b]) ++
      Delta.runLeaves row false (b :: minus.reverse ++ [a]) at he
    rw [endpoint_leaves hb, endpoint_leaves ha] at he
    rcases List.mem_append.mp he with he | he
    · rcases List.mem_append.mp he with he | he
      · exact hp e he
      · exact runLeaves_groups row hr true _ e he
    · exact runLeaves_groups row hr false _ e he

private theorem runDerivation_groups {row : ℕ} {p q : Delta.PartialModel}
    {rs : List (List ℕ)} (h : Delta.RunDerivation row p rs q)
    (hr : 7 ≤ row) (hp : ∀ e ∈ p.leaves, RowGroup e) :
    ∀ e ∈ q.leaves, RowGroup e := by
  induction h with
  | nil => exact hp
  | step row p q m r rs one rest ih =>
    exact ih (by omega) (runChoice_groups one hr hp)

/-- Every actual witness leaf has the prescribed row/group/sign convention
of the relational generator plan. -/
theorem GeneratorPlan.rowGroup {M : Model} (P : GeneratorPlan M)
    (i : Fin M.leaves.length) : RowGroup (leafAt M i) := by
  have h : leafAt M i ∈ M.leaves := List.get_mem _ _
  have hp := runDerivation_groups P.derivation (by omega)
    (planBase_groups P.sourceInput P.targetInput P.ft P.fs)
  rw [P.modelEq] at h
  exact hp _ h

theorem leaf_group_source {D : Three} {I : Incidence D} {F : Skeleton I}
    (W : CertifiedFiniteWitness F) (i : Fin W.witness.model.leaves.length)
    (h : (leafAt W.witness.model i).group = 0) : (W.witness.edgeOf i).1 = .source := by
  have hg := GeneratorPlan.rowGroup W.plan i
  have hr : (leafAt W.witness.model i).row < 3 := by
    rcases hg with hg | hg | hg <;> omega
  have hv := W.exteriorRow i (by omega) false
  cases hc : (W.witness.edgeOf i).1
  · rfl
  · rw [hc] at hv
    rcases hv.2 with h | h | h | h <;> omega

theorem leaf_group_target {D : Three} {I : Incidence D} {F : Skeleton I}
    (W : CertifiedFiniteWitness F) (i : Fin W.witness.model.leaves.length)
    (h : (leafAt W.witness.model i).group = 1) : (W.witness.edgeOf i).1 = .target := by
  have hg := GeneratorPlan.rowGroup W.plan i
  have hr : 3 ≤ (leafAt W.witness.model i).row ∧ (leafAt W.witness.model i).row < 7 := by
    rcases hg with hg | hg | hg <;> omega
  have hv := W.exteriorRow i hr.2 false
  cases hc : (W.witness.edgeOf i).1
  · rw [hc] at hv
    rcases hv.2 with h | h | h <;> omega
  · rfl

/-- A group is physically confined to one placement: exterior groups by
their rows, internal groups by the same actual straight run. -/
theorem same_group_placement {D : Three} {I : Incidence D} {F : Skeleton I}
    (W : CertifiedFiniteWitness F) (i j : Fin W.witness.model.leaves.length)
    (h : (leafAt W.witness.model i).group = (leafAt W.witness.model j).group) :
    (W.witness.edgeOf i).1 = (W.witness.edgeOf j).1 := by
  by_cases h0 : (leafAt W.witness.model i).group = 0
  · rw [leaf_group_source W i h0, leaf_group_source W j (h.symm.trans h0)]
  by_cases h1 : (leafAt W.witness.model i).group = 1
  · rw [leaf_group_target W i h1, leaf_group_target W j (h.symm.trans h1)]
  have hi := GeneratorPlan.rowGroup W.plan i
  have hj := GeneratorPlan.rowGroup W.plan j
  have hi' : 7 ≤ (leafAt W.witness.model i).row ∧
      (leafAt W.witness.model i).group = (leafAt W.witness.model i).row - 5 := by
    rcases hi with hi | hi | hi <;> omega
  have hj' : 7 ≤ (leafAt W.witness.model j).row ∧
      (leafAt W.witness.model j).group = (leafAt W.witness.model j).row - 5 := by
    rcases hj with hj | hj | hj <;> omega
  exact (W.internalRun i j hi'.1 (by omega)).1

/-- Placement changes depend on the parity of the number of congruence
steps, not on the number of raw edges in a path. -/
theorem pathPlacement {D : Three} {G : RetainedDiagram D} {O : Overlap G}
    (P : EdgePath O) (j : ℕ) (hj : j ≤ P.length) :
    (P.edge j).1 = if j % 4 = 1 ∨ j % 4 = 2 then (P.edge 0).1.other else (P.edge 0).1 := by
  induction j with
  | zero => simp
  | succ j ih =>
    have hlt : j < P.length := by omega
    have hprev := ih (by omega)
    by_cases he : j % 2 = 0
    · have hs := P.step j hlt
      rw [if_pos he] at hs
      rw [hs]
      change (P.edge j).1.other = _
      rw [hprev]
      by_cases h : j % 4 = 1 ∨ j % 4 = 2
      · have h' : ¬ ((j+1) % 4 = 1 ∨ (j+1) % 4 = 2) := by omega
        rw [if_pos h, if_neg h']
        cases (P.edge 0).1 <;> rfl
      · have h' : (j+1) % 4 = 1 ∨ (j+1) % 4 = 2 := by omega
        rw [if_neg h, if_pos h']
    · have hs := P.step j hlt
      rw [if_neg he] at hs
      rw [hs, O.samePlacement, hprev]
      by_cases h : j % 4 = 1 ∨ j % 4 = 2
      · have h' : (j+1) % 4 = 1 ∨ (j+1) % 4 = 2 := by omega
        rw [if_pos h, if_pos h']
      · have h' : ¬ ((j+1) % 4 = 1 ∨ (j+1) % 4 = 2) := by omega
        rw [if_neg h, if_neg h']

theorem samePlacement_length_mod_four {D : Three} {G : RetainedDiagram D} {O : Overlap G}
    (P : EdgePath O) (h : (P.edge P.length).1 = (P.edge 0).1) :
    P.length % 4 = 3 := by
  have hp := pathPlacement P P.length le_rfl
  have ho := P.oddLength
  by_contra hn
  have hm : P.length % 4 = 1 := by omega
  rw [if_pos (Or.inl hm), h] at hp
  cases hc : (P.edge 0).1 <;> simp [hc, Placement.other] at hp

theorem same_group_path_mod_four {D : Three} {I : Incidence D} {F : Skeleton I}
    (W : CertifiedFiniteWitness F) (i : Fin W.witness.model.leaves.length)
    (h : (leafAt W.witness.model i).group =
      (leafAt W.witness.model (W.witness.pairing.mate i)).group) :
    (W.witness.path i).length % 4 = 3 := by
  apply samePlacement_length_mod_four
  rw [W.witness.pathStart, W.witness.pathFinish]
  exact (same_group_placement W i _ h).symm


/-- Linear part of the original isometry, not a chosen auxiliary motion. -/
def linearPart (f : Plane ≃ᵢ Plane) : Plane ≃ₗᵢ[ℝ] Plane :=
  f.toRealLinearIsometryEquiv

def motionDet (f : Plane ≃ᵢ Plane) : ℝ :=
  (linearPart f (unitVec 0)) 0 * (linearPart f (unitVec 1)) 1 -
    (linearPart f (unitVec 1)) 0 * (linearPart f (unitVec 0)) 1

def motionHand (f : Plane ≃ᵢ Plane) : ℤ := if motionDet f = 1 then 1 else -1

def motionPhase (f : Plane ≃ᵢ Plane) : ℝ := physicalPhase (linearPart f (unitVec 0))

theorem motionDet_unit (f : Plane ≃ᵢ Plane) : motionDet f = 1 ∨ motionDet f = -1 := by
  have h := affineOfMotion_detSign (⊤ : Subfield ℝ) f (fun _ _ => by simp)
  simpa only [motionDet, AffineK.determinant, affineOfMotion, linearPart,
    IsometryEquiv.toRealLinearIsometryEquiv_apply] using h

theorem motionHand_unit (f : Plane ≃ᵢ Plane) :
    motionHand f = 1 ∨ motionHand f = -1 := by
  unfold motionHand
  split <;> simp

theorem motionHand_det (f : Plane ≃ᵢ Plane) : (motionHand f : ℝ) = motionDet f := by
  rcases motionDet_unit f with h | h <;> simp [motionHand, h]

theorem norm_unitVec (i : Fin 2) : ‖unitVec i‖ = 1 := by
  have h := EuclideanSpace.real_norm_sq_eq (unitVec i)
  rw [Fin.sum_univ_two] at h
  fin_cases i <;> simp [unitVec] at h <;> nlinarith [norm_nonneg (unitVec 0), norm_nonneg (unitVec 1)]

theorem linearPart_components (f : Plane ≃ᵢ Plane) (v : Plane) (j : Fin 2) :
    linearPart f v j =
      v 0 * linearPart f (unitVec 0) j + v 1 * linearPart f (unitVec 1) j := by
  have h : linearPart f v =
      v 0 • linearPart f (unitVec 0) + v 1 • linearPart f (unitVec 1) := calc
    _ = linearPart f (v 0 • unitVec 0 + v 1 • unitVec 1) :=
      congrArg (linearPart f) (plane_decompose v)
    _ = _ := by rw [map_add, map_smul, map_smul]
  have h' := congrArg (fun w : Plane => w j) h
  simpa using h'

theorem linearPart_columns (f : Plane ≃ᵢ Plane) :
    let a := motionPhase f * Real.pi
    (linearPart f (unitVec 0)) 0 = Real.cos a ∧
    (linearPart f (unitVec 0)) 1 = Real.sin a ∧
    (linearPart f (unitVec 1)) 0 = -(motionHand f : ℝ) * Real.sin a ∧
    (linearPart f (unitVec 1)) 1 = (motionHand f : ℝ) * Real.cos a := by
  let L := linearPart f
  have hnorm (v : Plane) :
      (L v 0)^2 + (L v 1)^2 = (v 0)^2 + (v 1)^2 := by
    have h := congrArg (fun x : ℝ => x^2) (L.norm_map v)
    change ‖L v‖ ^ 2 = ‖v‖ ^ 2 at h
    rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq,
      Fin.sum_univ_two, Fin.sum_univ_two] at h
    exact h
  have h0 := hnorm (unitVec 0)
  have h1 := hnorm (unitVec 1)
  have h2 := hnorm (unitVec 0 + unitVec 1)
  simp [unitVec] at h0 h1 h2
  let a := L (unitVec 0) 0
  let b := L (unitVec 0) 1
  let c := L (unitVec 1) 0
  let d := L (unitVec 1) 1
  have hn : a^2 + b^2 = 1 := by simpa [a,b,unitVec] using h0
  have hdot : a*c + b*d = 0 := by
    dsimp [a,b,c,d,unitVec]
    nlinarith only [h0,h1,h2]
  have hdet : a*d - c*b = (motionHand f : ℝ) := (motionHand_det f).symm
  have hc : c = -(motionHand f : ℝ) * b := calc
    c = (a^2+b^2)*c := by rw [hn,one_mul]
    _ = a*(a*c+b*d)-b*(a*d-c*b) := by ring
    _ = _ := by rw [hdot,hdet]; ring
  have hd : d = (motionHand f : ℝ)*a := calc
    d = (a^2+b^2)*d := by rw [hn,one_mul]
    _ = b*(a*c+b*d)+a*(a*d-c*b) := by ring
    _ = _ := by rw [hdot,hdet]; ring
  have hv := physicalPhase_coordinates (L (unitVec 0))
  rw [L.norm_map, norm_unitVec] at hv
  simp only [one_mul] at hv
  change a = Real.cos (motionPhase f * Real.pi) ∧
    b = Real.sin (motionPhase f * Real.pi) ∧
    c = -(motionHand f : ℝ) * Real.sin (motionPhase f * Real.pi) ∧
    d = (motionHand f : ℝ) * Real.cos (motionPhase f * Real.pi)
  refine ⟨hv.1,hv.2,?_,?_⟩
  · rw [hc, ← hv.2]
  · rw [hd, ← hv.1]

/-- The angular action of every actual isometry, including reflection. -/
theorem physicalPhase_motion (f : Plane ≃ᵢ Plane) (v : Plane) (hv : v ≠ 0) :
    FullTurn (motionPhase f + (motionHand f : ℝ) * physicalPhase v)
      (physicalPhase (linearPart f v)) := by
  obtain ⟨ha,hb,hc,hd⟩ := linearPart_columns f
  obtain ⟨hx,hy⟩ := physicalPhase_coordinates v
  obtain ⟨hx',hy'⟩ := physicalPhase_coordinates (linearPart f v)
  rw [LinearIsometryEquiv.norm_map] at hx' hy'
  have h0 := linearPart_components f v 0
  have h1 := linearPart_components f v 1
  rw [ha,hc,hx,hy,hx'] at h0
  rw [hb,hd,hx,hy,hy'] at h1
  apply fullTurn_of_trig
  · apply mul_left_cancel₀ (norm_ne_zero_iff.mpr hv)
    rcases motionHand_unit f with h | h
    · simp [h,add_mul,Real.cos_add] at h0 ⊢
      linarith only [h0]
    · simp [h,add_mul,Real.cos_add,Real.cos_neg,Real.sin_neg] at h0 ⊢
      linarith only [h0]
  · apply mul_left_cancel₀ (norm_ne_zero_iff.mpr hv)
    rcases motionHand_unit f with h | h
    · simp [h,add_mul,Real.sin_add] at h1 ⊢
      linarith only [h1]
    · simp [h,add_mul,Real.sin_add,Real.cos_neg,Real.sin_neg] at h1 ⊢
      linarith only [h1]

/-- Actual source-to-target congruence has its physical phase equation. -/
theorem slotPhase_congruence {D : Three} {G : RetainedDiagram D}
    (e : Fin G.edgeCount) (b : Bool) :
    FullTurn (motionPhase (D.motion (G.owner e)) +
      (motionHand (D.motion (G.owner e)) : ℝ) *
        physicalPhase (slotRay (G := G) (.source,e) b))
      (physicalPhase (slotRay (G := G) (.target,e) b)) := by
  rw [slotRay_congruence]
  exact physicalPhase_motion _ _ (slotRay_nonzero _ _)

/-- Rational physical motion angles yield K-linearity on real plane
coordinates, without any assertion about the translation vector. -/
theorem motion_mem_of_rational (f : Plane ≃ᵢ Plane)
    (h : RationalPhase (motionPhase f)) (v : Plane)
    (hv : ∀ j : Fin 2, v j ∈ realCyclotomic) (j : Fin 2) :
    (f v - f 0) j ∈ realCyclotomic := by
  obtain ⟨q,hq⟩ := h
  obtain ⟨ha,hb,hc,hd⟩ := linearPart_columns f
  rw [hq] at ha hb hc hd
  have hcos := cos_rat_pi_mem q
  have hsin := sin_rat_pi_mem q
  have hsign : (motionHand f : ℝ) ∈ realCyclotomic := by
    rcases motionHand_unit f with h | h <;> simp [h]
  have h0 : ∀ k : Fin 2, linearPart f (unitVec 0) k ∈ realCyclotomic := by
    intro k
    fin_cases k
    · change linearPart f (unitVec 0) 0 ∈ realCyclotomic
      rw [ha]
      exact hcos
    · change linearPart f (unitVec 0) 1 ∈ realCyclotomic
      rw [hb]
      exact hsin
  have h1 : ∀ k : Fin 2, linearPart f (unitVec 1) k ∈ realCyclotomic := by
    intro k
    fin_cases k
    · change linearPart f (unitVec 1) 0 ∈ realCyclotomic
      rw [hc]
      exact realCyclotomic.mul_mem (realCyclotomic.neg_mem hsign) hsin
    · change linearPart f (unitVec 1) 1 ∈ realCyclotomic
      rw [hd]
      exact realCyclotomic.mul_mem hsign hcos
  have hlin := linearPart_components f v j
  have he : linearPart f v j = (f v - f 0) j := rfl
  rw [← he,hlin]
  exact realCyclotomic.add_mem (realCyclotomic.mul_mem (hv 0) (h0 j))
    (realCyclotomic.mul_mem (hv 1) (h1 j))

theorem directionControl_of_physicalPhases {D : Three} {G : RetainedDiagram D}
    (hm : ∀ i, RationalPhase (motionPhase (D.motion i)))
    (hp : ∀ c p, p ∈ G.passCarrier c → RationalPhase (physicalPhase (p.2-p.1))) :
    DirectionControl realCyclotomic G :=
  ⟨fun i v hv j => motion_mem_of_rational (D.motion i) (hm i) v hv j,
    fun c p h => physicalPhase_direction _ (hp c p h)⟩


/-- Three concrete orientation identities still needed from positive
boundary traversal. They concern the same tagged diagram and slots, not
the desired sign of a completed leaf path. -/
structure OrientedIncidence {D : Three} {I : Incidence D} {F : Skeleton I}
    (W : CertifiedFiniteWitness F) : Prop where
  motion : ∀ i, motionHand (D.motion i) =
    if W.provenance.forward .source i = W.provenance.forward .target i then 1 else -1
  twin : ∀ e, W.witness.overlap.twin e ≠ e →
    W.witness.overlap.flip e =
      (W.provenance.forward e.1 (W.witness.diagram.owner e.2) ==
       W.provenance.forward e.1 (W.witness.diagram.owner (W.witness.overlap.twin e).2))
  leaf : ∀ i, W.witness.encodeFlip i =
    !W.provenance.forward (W.witness.edgeOf i).1
      (W.witness.diagram.owner (W.witness.edgeOf i).2)

def slotWeight {D : Three} {G : RetainedDiagram D}
    (forward : Placement → Fin 3 → Bool) (e : Occurrence G) (b : Bool) : ℤ :=
  if b = forward e.1 (G.owner e.2) then -1 else 1

def chartWeight {D : Three} {G : RetainedDiagram D}
    (forward : Placement → Fin 3 → Bool) (eps : ℤ)
    (e : Occurrence G) (b : Bool) : ℤ :=
  (if e.1 = .source then 1 else eps) * slotWeight forward e b

theorem chartWeight_unit {D : Three} {G : RetainedDiagram D}
    (forward : Placement → Fin 3 → Bool) (eps : ℤ)
    (he : eps = 1 ∨ eps = -1) (e : Occurrence G) (b : Bool) :
    chartWeight forward eps e b = 1 ∨ chartWeight forward eps e b = -1 := by
  rcases e with ⟨c,e⟩
  cases c <;> rcases he with rfl | rfl <;>
    by_cases h : b = forward _ (G.owner e) <;> simp [chartWeight,slotWeight,h]

private theorem chartWeight_congruent {D : Three} {I : Incidence D} {F : Skeleton I}
    {W : CertifiedFiniteWitness F} (H : OrientedIncidence W)
    (eps : ℤ) (he : eps = 1 ∨ eps = -1)
    (e : Occurrence W.witness.diagram) (b : Bool) :
    chartWeight W.provenance.forward eps (congruent e) b =
      (eps * motionHand (D.motion (W.witness.diagram.owner e.2))) *
        chartWeight W.provenance.forward eps e b := by
  rcases e with ⟨c,e⟩
  have hm := H.motion (W.witness.diagram.owner e)
  change chartWeight W.provenance.forward eps (congruent (c,e)) b =
    (eps * motionHand (D.motion (W.witness.diagram.owner e))) *
      chartWeight W.provenance.forward eps (c,e) b
  rw [hm]
  cases c <;> cases b <;> rcases he with rfl | rfl <;>
    cases hs : W.provenance.forward .source (W.witness.diagram.owner e) <;>
    cases ht : W.provenance.forward .target (W.witness.diagram.owner e) <;>
    simp [chartWeight,slotWeight,congruent,Placement.other,hs,ht]

private theorem chartWeight_overlap {D : Three} {I : Incidence D} {F : Skeleton I}
    {W : CertifiedFiniteWitness F} (H : OrientedIncidence W)
    (eps : ℤ) (e : Occurrence W.witness.diagram) (b : Bool)
    (hn : W.witness.overlap.twin e ≠ e) :
    chartWeight W.provenance.forward eps (W.witness.overlap.twin e)
      (if W.witness.overlap.flip e then !b else b) =
        -chartWeight W.provenance.forward eps e b := by
  unfold chartWeight slotWeight
  rw [W.witness.overlap.samePlacement e, H.twin e hn]
  cases hs : W.provenance.forward e.1 (W.witness.diagram.owner e.2) <;>
    cases ht : W.provenance.forward e.1 (W.witness.diagram.owner (W.witness.overlap.twin e).2) <;>
    cases b <;> simp [hs,ht]

def pathHand {D : Three} {G : RetainedDiagram D} {O : Overlap G}
    (sign : Fin 3 → ℤ) (P : EdgePath O) : ℕ → ℤ
  | 0 => 1
  | j+1 => (if j % 2 = 0 then sign (G.owner (P.edge j).2) else 1) * pathHand sign P j

theorem pathHand_eq_pathSign {D : Three} {G : RetainedDiagram D} {O : Overlap G}
    (A : RaySteps O) (P : EdgePath O) (j : ℕ) :
    pathHand A.sign P j = A.pathSign P j := by
  induction j with
  | zero => rfl
  | succ j ih => simp only [pathHand,RaySteps.pathSign,ih]

def overlapWeight (j : ℕ) : ℤ := if 2 ≤ j % 4 then -1 else 1

private theorem overlapWeight_even (j : ℕ) (h : j % 2 = 0) :
    overlapWeight (j+1) = overlapWeight j := by
  unfold overlapWeight
  by_cases h' : 2 ≤ j % 4
  · rw [if_pos h', if_pos (by omega : 2 ≤ (j+1) % 4)]
  · rw [if_neg h', if_neg (by omega : ¬ 2 ≤ (j+1) % 4)]

private theorem overlapWeight_odd (j : ℕ) (h : j % 2 ≠ 0) :
    overlapWeight (j+1) = -overlapWeight j := by
  unfold overlapWeight
  by_cases h' : 2 ≤ j % 4
  · rw [if_pos h', if_neg (by omega : ¬ 2 ≤ (j+1) % 4)]
    norm_num
  · rw [if_neg h', if_pos (by omega : 2 ≤ (j+1) % 4)]

/-- Accumulated determinant sign, with the alternating overlap reversal
counted independently. In particular no sign is assigned from a pairing bit. -/
theorem path_weight {D : Three} {I : Incidence D} {F : Skeleton I}
    {W : CertifiedFiniteWitness F} (H : OrientedIncidence W)
    (eps : ℤ) (he : eps = 1 ∨ eps = -1)
    (P : EdgePath W.witness.overlap) (j : ℕ) (b : Bool) (hj : j ≤ P.length) :
    chartWeight W.provenance.forward eps (P.edge j) (P.bit j b) =
      overlapWeight j * pathHand (fun i => eps * motionHand (D.motion i)) P j *
        chartWeight W.provenance.forward eps (P.edge 0) b := by
  induction j with
  | zero => rw [P.initialBit]; simp [overlapWeight,pathHand]
  | succ j ih =>
    have hlt : j < P.length := by omega
    have hp := ih (by omega)
    by_cases h : j % 2 = 0
    · simp only [P.step j hlt,P.bitStep j b hlt,if_pos h,pathHand,overlapWeight_even j h]
      rw [chartWeight_congruent H eps he, hp]
      ring
    · simp only [P.step j hlt,P.bitStep j b hlt,if_neg h,pathHand,overlapWeight_odd j h,one_mul]
      rw [chartWeight_overlap H eps _ _ (P.interiorNotLeaf j (by omega) hlt),hp]
      ring

/-- On a positively encoded leaf, the chart weight is exactly the
placement weight, with a minus sign at the finish slot. -/
theorem encoded_weight {D : Three} {I : Incidence D} {F : Skeleton I}
    {W : CertifiedFiniteWitness F} (H : OrientedIncidence W)
    (eps : ℤ) (i : Fin W.witness.model.leaves.length) (b : Bool) :
    chartWeight W.provenance.forward eps (W.witness.edgeOf i)
      (if W.witness.encodeFlip i then !b else b) =
      (if (W.witness.edgeOf i).1 = .source then 1 else eps) * (if b then -1 else 1) := by
  rw [H.leaf i]
  cases h : W.provenance.forward (W.witness.edgeOf i).1
      (W.witness.diagram.owner (W.witness.edgeOf i).2) <;> cases b <;>
    simp [chartWeight,slotWeight,h]

/-- Same-group leaf paths return to the same placement. Their actual
path determinant is +1 for reversal and -1 for preservation of the bit. -/
theorem same_group_pathHand {D : Three} {I : Incidence D} {F : Skeleton I}
    {W : CertifiedFiniteWitness F} (H : OrientedIncidence W)
    (eps : ℤ) (he : eps = 1 ∨ eps = -1) (i : Fin W.witness.model.leaves.length)
    (hg : (leafAt W.witness.model i).group =
      (leafAt W.witness.model (W.witness.pairing.mate i)).group) :
    pathHand (fun j => eps * motionHand (D.motion j)) (W.witness.path i)
      (W.witness.path i).length = if W.witness.pairing.reverseEnds i then 1 else -1 := by
  let P := W.witness.path i
  let b : Bool := if W.witness.encodeFlip i then !false else false
  have hp := path_weight H eps he P P.length b le_rfl
  have hs := W.witness.pathSlots i false
  change P.bit P.length b = _ at hs
  change chartWeight W.provenance.forward eps (P.edge P.length) (P.bit P.length b) = _ at hp
  rw [hs] at hp
  have hstart : P.edge 0 = W.witness.edgeOf i := W.witness.pathStart i
  have hfinish : P.edge P.length = W.witness.edgeOf (W.witness.pairing.mate i) := W.witness.pathFinish i
  rw [hstart,hfinish] at hp
  have hw0 := encoded_weight H eps i false
  change chartWeight W.provenance.forward eps (W.witness.edgeOf i) b = _ at hw0
  have hw1 := encoded_weight H eps (W.witness.pairing.mate i)
    (if W.witness.pairing.reverseEnds i then !false else false)
  rw [hw0,hw1] at hp
  have hc := same_group_placement W i _ hg
  rw [← hc] at hp
  have hmod : P.length % 4 = 3 := same_group_path_mod_four W i hg
  simp only [overlapWeight,hmod,show 2 ≤ (3 : ℕ) by decide,if_true] at hp
  cases hr : W.witness.pairing.reverseEnds i <;>
    cases hp' : (W.witness.edgeOf i).1 <;> rcases he with rfl | rfl <;>
    simp [hr,hp'] at hp ⊢ <;> linarith only [hp]

/-- Anchor rules out three motions of identical handedness, using actual
slot transport rather than a presumed mixed chart. -/
theorem anchor_mixed {D : Three} {I : Incidence D} {F : Skeleton I}
    {W : CertifiedFiniteWitness F} (H : OrientedIncidence W)
    (ha : Anchor W.witness.pairing) :
    ¬ ∀ j : Fin 3, motionHand (D.motion j) = motionHand (D.motion 0) := by
  intro hall
  let eps := motionHand (D.motion 0)
  have he : eps = 1 ∨ eps = -1 := motionHand_unit _
  obtain ⟨i,_,hg,hr⟩ := ha
  have hp := same_group_pathHand H eps he i hg
  rw [hr] at hp
  have hs (j : Fin 3) : eps * motionHand (D.motion j) = 1 := by
    rw [hall j]
    change eps * eps = 1
    rcases he with h | h <;> simp [h]
  have hprod (j : ℕ) : pathHand (fun j => eps * motionHand (D.motion j))
      (W.witness.path i) j = 1 := by
    induction j with
    | zero => rfl
    | succ j ih => simp [pathHand,hs,ih]
  rw [hprod] at hp
  norm_num at hp

end CurvedDudeney.Zeta
