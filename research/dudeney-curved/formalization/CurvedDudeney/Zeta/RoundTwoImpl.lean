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
  cases O.flip e <;> cases b <;> simp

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
    · have ht := slotRay_congruence (G := G) e (P.bit j b)
      simp [congruent, Placement.other, ht]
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
  · rcases hv.2 with ⟨hr,hvr⟩ | ⟨hr,hvr⟩ | ⟨hr,hvr⟩
    · subst r
      have hw' : w 1 = 0 := by simpa using hw.2
      exact hdir 1 0 (by simp [K]) (by simp [K]) (Or.inl one_ne_zero)
        ((w-v) 0) (by ring) (by simp [hvr,hw'])
    · subst r
      have hw' : w 1 = Real.sqrt 3 * (2 - w 0) := by simpa using hw.2
      apply hdir 1 (-Real.sqrt 3) (by simp [K]) (K.neg_mem sqrt_three_mem_realCyclotomic)
        (Or.inl one_ne_zero) ((w-v) 0)
      · ring
      · simp only [PiLp.sub_apply]
        nlinarith only [hvr,hw']
    · subst r
      have hw' : w 1 = Real.sqrt 3 * w 0 := by simpa using hw.2
      apply hdir 1 (Real.sqrt 3) (by simp [K]) sqrt_three_mem_realCyclotomic
        (Or.inl one_ne_zero) ((w-v) 0)
      · ring
      · simp only [PiLp.sub_apply]
        nlinarith only [hvr,hw']
  · rcases hv.2 with ⟨hr,hvr⟩ | ⟨hr,hvr⟩ | ⟨hr,hvr⟩ | ⟨hr,hvr⟩
    · subst r
      have hw' : w 1 = 0 := by simpa using hw.2
      exact hdir 1 0 (by simp [K]) (by simp [K]) (Or.inl one_ne_zero)
        ((w-v) 0) (by ring) (by simp [hvr,hw'])
    · subst r
      have hw' : w 0 = equalAreaSide := by simpa using hw.2
      exact hdir 0 1 (by simp [K]) (by simp [K]) (Or.inr one_ne_zero)
        ((w-v) 1) (by simp [hvr,hw']) (by ring)
    · subst r
      have hw' : w 1 = equalAreaSide := by simpa using hw.2
      exact hdir 1 0 (by simp [K]) (by simp [K]) (Or.inl one_ne_zero)
        ((w-v) 0) (by ring) (by simp [hvr,hw'])
    · subst r
      have hw' : w 0 = 0 := by simpa using hw.2
      exact hdir 0 1 (by simp [K]) (by simp [K]) (Or.inr one_ne_zero)
        ((w-v) 1) (by simp [hvr,hw']) (by ring)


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
  have hm : ∀ e ∈ M.leaves, RowGroup e := by
    rw [P.modelEq]
    exact hp
  exact hm _ h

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
  rcases motionDet_unit f with h | h <;> norm_num [motionHand, h]

theorem norm_unitVec (i : Fin 2) : ‖unitVec i‖ = 1 := by
  simp [unitVec]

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
  have hcos : a = Real.cos (motionPhase f * Real.pi) := hv.1
  have hsin : b = Real.sin (motionPhase f * Real.pi) := hv.2
  exact ⟨hcos,hsin,hc.trans (congrArg (fun x => -(motionHand f : ℝ)*x) hsin),
    hd.trans (congrArg (fun x => (motionHand f : ℝ)*x) hcos)⟩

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
    rw [h0]
    rcases motionHand_unit f with h | h
    · simp [h,add_mul,Real.cos_add]
      ring
    · simp [h,add_mul,Real.cos_add,Real.cos_neg,Real.sin_neg]
      ring
  · apply mul_left_cancel₀ (norm_ne_zero_iff.mpr hv)
    rw [h1]
    rcases motionHand_unit f with h | h
    · simp [h,add_mul,Real.sin_add]
      ring
    · simp [h,add_mul,Real.sin_add,Real.cos_neg,Real.sin_neg]
      ring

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
  have he : linearPart f v j = (f v - f 0) j := by simp [linearPart]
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
  unfold chartWeight slotWeight
  rcases he with rfl | rfl <;> split <;> split <;> decide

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
    cases b <;> simp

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
    | succ j ih => rw [pathHand,ih]; split <;> simp [hs]
  rw [hprod] at hp
  norm_num at hp


theorem FullTurn.trans {x y z : ℝ} (h : FullTurn x y) (h' : FullTurn y z) :
    FullTurn x z := by
  obtain ⟨k,hk⟩ := h
  obtain ⟨l,hl⟩ := h'
  refine ⟨k+l,?_⟩
  rw [hl,hk]
  push_cast
  ring

theorem FullTurn.add {x y : ℝ} (h : FullTurn x y) (a : ℝ) :
    FullTurn (x+a) (y+a) := by
  obtain ⟨k,hk⟩ := h
  exact ⟨k,by rw [hk]; ring⟩

theorem FullTurn.toRelation {x y : ℝ} (h : FullTurn x y) (delta : ℝ) :
    RayRelation delta 1 x y := by
  obtain ⟨k,hk⟩ := h
  exact ⟨0,k,by simpa using hk⟩

theorem rational_add {x y : ℝ} (hx : RationalPhase x) (hy : RationalPhase y) :
    RationalPhase (x+y) := by
  obtain ⟨q,hq⟩ := hx
  obtain ⟨r,hr⟩ := hy
  exact ⟨q+r,by rw [hq,hr]; push_cast; rfl⟩

theorem rational_sub {x y : ℝ} (hx : RationalPhase x) (hy : RationalPhase y) :
    RationalPhase (x-y) := by
  obtain ⟨q,hq⟩ := hx
  obtain ⟨r,hr⟩ := hy
  exact ⟨q-r,by rw [hq,hr]; push_cast; rfl⟩

theorem rational_int_mul (n : ℤ) {x : ℝ} (hx : RationalPhase x) :
    RationalPhase ((n : ℝ)*x) := by
  obtain ⟨q,hq⟩ := hx
  exact ⟨(n : ℚ)*q,by rw [hq]; push_cast; rfl⟩

/-- The order refers to actual piece indices, not relabelled isometries. -/
structure MixedMotions (D : Three) where
  first : Fin 3
  second : Fin 3
  third : Fin 3
  covers : ∀ i, i = first ∨ i = second ∨ i = third
  same : motionHand (D.motion second) = motionHand (D.motion first)
  opposite : motionHand (D.motion third) = -motionHand (D.motion first)

private theorem opposite_hand {f g : Plane ≃ᵢ Plane}
    (h : motionHand f ≠ motionHand g) : motionHand g = -motionHand f := by
  rcases motionHand_unit f with hf | hf <;> rcases motionHand_unit g with hg | hg <;> omega

theorem mixedMotions_of_anchor {D : Three} {I : Incidence D} {F : Skeleton I}
    {W : CertifiedFiniteWitness F} (H : OrientedIncidence W) (ha : Anchor W.witness.pairing) :
    Nonempty (MixedMotions D) := by
  have hm := anchor_mixed H ha
  by_cases h01 : motionHand (D.motion 0) = motionHand (D.motion 1)
  · by_cases h02 : motionHand (D.motion 0) = motionHand (D.motion 2)
    · exfalso
      apply hm
      intro i
      fin_cases i <;> first | rfl | exact h01.symm | exact h02.symm
    · exact ⟨⟨0,1,2,by intro i; fin_cases i <;> decide,h01.symm,opposite_hand h02⟩⟩
  · by_cases h02 : motionHand (D.motion 0) = motionHand (D.motion 2)
    · exact ⟨⟨0,2,1,by intro i; fin_cases i <;> decide,h02.symm,opposite_hand h01⟩⟩
    · have h1 := opposite_hand h01
      have h2 := opposite_hand h02
      refine ⟨⟨1,2,0,by intro i; fin_cases i <;> decide,h2.trans h1.symm,?_⟩⟩
      omega

def MixedMotions.chart {D : Three} (M : MixedMotions D) : ChartParameters :=
  ⟨motionHand (D.motion M.first), motionHand_unit _,
    motionPhase (D.motion M.first), motionPhase (D.motion M.second),
    motionPhase (D.motion M.third)⟩

def MixedMotions.chartRay {D : Three} {G : RetainedDiagram D} (M : MixedMotions D)
    (e : Occurrence G) (b : Bool) : ℝ :=
  match e.1 with
  | .source => physicalPhase (slotRay e b) + M.chart.t
  | .target => (M.chart.epsilon : ℝ) * physicalPhase (slotRay e b) + M.chart.s

def MixedMotions.sign {D : Three} (M : MixedMotions D) (i : Fin 3) : ℤ :=
  M.chart.epsilon * motionHand (D.motion i)

theorem MixedMotions.sign_unit {D : Three} (M : MixedMotions D) (i : Fin 3) :
    M.sign i = 1 ∨ M.sign i = -1 := by
  rcases M.chart.epsilonUnit with h | h <;>
    rcases motionHand_unit (D.motion i) with hi | hi <;> simp [MixedMotions.sign,h,hi]

theorem MixedMotions.sign_first {D : Three} (M : MixedMotions D) :
    M.sign M.first = 1 := by
  change motionHand (D.motion M.first) * motionHand (D.motion M.first) = 1
  rcases motionHand_unit (D.motion M.first) with h | h <;> simp [h]

theorem MixedMotions.sign_second {D : Three} (M : MixedMotions D) :
    M.sign M.second = 1 := by
  unfold MixedMotions.sign
  rw [M.same]
  exact M.sign_first

theorem MixedMotions.sign_third {D : Three} (M : MixedMotions D) :
    M.sign M.third = -1 := by
  unfold MixedMotions.sign
  rw [M.opposite,mul_neg]
  have h := M.sign_first
  unfold MixedMotions.sign at h
  rw [h]

theorem MixedMotions.chart_congruence {D : Three} {G : RetainedDiagram D}
    (M : MixedMotions D) (e : Fin G.edgeCount) (b : Bool) :
    RayRelation M.chart.delta (M.sign (G.owner e))
      (M.chartRay (G := G) (.source,e) b) (M.chartRay (G := G) (.target,e) b) := by
  let x := physicalPhase (slotRay (G := G) (.source,e) b)
  let y := physicalPhase (slotRay (G := G) (.target,e) b)
  obtain ⟨k,hk⟩ := slotPhase_congruence (G := G) e b
  change y = motionPhase (D.motion (G.owner e)) +
    (motionHand (D.motion (G.owner e)) : ℝ) * x + 2*(k : ℝ) at hk
  change RayRelation M.chart.delta (M.sign (G.owner e))
    (x+M.chart.t) ((M.chart.epsilon : ℝ)*y+M.chart.s)
  rcases M.covers (G.owner e) with h | h | h
  · rw [h] at hk ⊢
    rw [M.sign_first]
    exact M.chart.action0 x y k hk
  · rw [h] at hk ⊢
    rw [M.sign_second]
    rw [M.same] at hk
    exact M.chart.action1 x y k hk
  · rw [h] at hk ⊢
    rw [M.sign_third]
    rw [M.opposite] at hk
    push_cast at hk
    exact M.chart.action2 x y k (by change y = motionPhase (D.motion M.third) - (motionHand (D.motion M.first) : ℝ) * x + 2 * (k : ℝ); linarith only [hk])

/-- Construct the first-round RaySteps structure from the actual angular
action of the original isometries and the overlap coordinates. -/
def MixedMotions.steps {D : Three} {G : RetainedDiagram D} (M : MixedMotions D)
    (O : Overlap G) : RaySteps O where
  delta := M.chart.delta
  ray := M.chartRay
  sign := M.sign
  signUnit := M.sign_unit
  congruence := by
    rintro ⟨c,e⟩ b
    cases c
    · exact M.chart_congruence e b
    · exact (M.chart_congruence e b).symm_unit (M.sign_unit (G.owner e))
  overlap := by
    intro e b h
    have hr := slotRay_overlap O e b h
    have he : M.chartRay (O.twin e) (if O.flip e then !b else b) = M.chartRay e b := by
      unfold MixedMotions.chartRay
      rw [O.samePlacement e,hr]
    rw [he]
    exact RayRelation.refl _ _

theorem MixedMotions.chart_otherEnd {D : Three} {G : RetainedDiagram D}
    (M : MixedMotions D) (e : Occurrence G) (b : Bool) :
    FullTurn (M.chartRay e b + 1) (M.chartRay e (!b)) := by
  obtain ⟨k,hk⟩ := physicalPhase_neg (slotRay e b) (slotRay_nonzero e b)
  rw [← slotRay_otherEnd e b] at hk
  rcases e with ⟨c,e⟩
  cases c
  · refine ⟨k,?_⟩
    change physicalPhase (slotRay (G := G) (.source,e) (!b)) + M.chart.t =
      physicalPhase (slotRay (G := G) (.source,e) b) + M.chart.t + 1 + 2*(k : ℝ)
    rw [hk]
    ring
  · rcases M.chart.epsilonUnit with he | he
    · refine ⟨k,?_⟩
      change (M.chart.epsilon : ℝ)*physicalPhase (slotRay (G := G) (.target,e) (!b)) + M.chart.s =
        (M.chart.epsilon : ℝ)*physicalPhase (slotRay (G := G) (.target,e) b) + M.chart.s + 1 + 2*(k : ℝ)
      rw [hk,he]
      push_cast
      ring
    · refine ⟨-k-1,?_⟩
      change (M.chart.epsilon : ℝ)*physicalPhase (slotRay (G := G) (.target,e) (!b)) + M.chart.s =
        (M.chart.epsilon : ℝ)*physicalPhase (slotRay (G := G) (.target,e) b) + M.chart.s + 1 + 2*((-k-1 : ℤ) : ℝ)
      rw [hk,he]
      push_cast
      ring

def PassLeafLink {D : Three} {I : Incidence D} {F : Skeleton I}
    (W : CertifiedFiniteWitness F) : Prop :=
  ∀ c p, p ∈ W.witness.diagram.passCarrier c →
    ∃ i : Fin W.witness.model.leaves.length, (W.witness.edgeOf i).1 = c ∧
      ∃ r : ℝ, p.2-p.1 = r • slotRay (W.witness.edgeOf i) (W.witness.encodeFlip i)


/-- Remaining geometric chart labels. The stronger FullTurn relation
does not allow arbitrary multiples of delta in identifying a physical
leaf with its row or run. The pass link uses the actual carrier and an
actual leaf, without requiring the length coefficient to be in K. -/
structure ChartLeafData {D : Three} {I : Incidence D} {F : Skeleton I}
    (W : CertifiedFiniteWitness F) (M : MixedMotions D) where
  phase : ℕ → ℝ
  offset : Fin W.witness.model.leaves.length → ℚ
  start : ∀ i, FullTurn (phase (leafAt W.witness.model i).group + (offset i : ℝ))
    (M.chartRay (W.witness.edgeOf i) (W.witness.encodeFlip i))
  halfOffset : ∀ i, (leafAt W.witness.model i).group = 0 →
    (leafAt W.witness.model (W.witness.pairing.mate i)).group = 0 →
    (leafAt W.witness.model i).row = (leafAt W.witness.model (W.witness.pairing.mate i)).row →
    offset (W.witness.pairing.mate i) = offset i
  sourceBase : FullTurn (phase 0) M.chart.t
  targetBase : FullTurn (phase 1) M.chart.s

def ChartLeafData.toActual {D : Three} {I : Incidence D} {F : Skeleton I}
    {W : CertifiedFiniteWitness F} {M : MixedMotions D}
    (L : ChartLeafData W M) (H : OrientedIncidence W) : ActualLeafPhases W.witness where
  steps := M.steps W.witness.overlap
  phase := L.phase
  offset := L.offset
  leaf := by
    intro i b
    cases b
    · simpa [MixedMotions.steps] using (L.start i).toRelation M.chart.delta
    · have hs := (L.start i).add 1
      have ht := M.chart_otherEnd (W.witness.edgeOf i) (W.witness.encodeFlip i)
      have hr := (hs.trans ht).toRelation M.chart.delta
      cases h : W.witness.encodeFlip i <;> simpa [MixedMotions.steps,h] using hr
  halfOffset := L.halfOffset
  reverseSame := by
    intro i hg hr
    rw [← pathHand_eq_pathSign]
    exact (same_group_pathHand H M.chart.epsilon M.chart.epsilonUnit i hg).trans (by simp [hr])
  forwardSame := by
    intro i hg hr
    rw [← pathHand_eq_pathSign]
    exact (same_group_pathHand H M.chart.epsilon M.chart.epsilonUnit i hg).trans (by simp [hr])

/-- Rational chart labels force the angles of all three ORIGINAL motions,
not merely of the two generators of an abstract phase group. -/
theorem ChartLeafData.motion_rational {D : Three} {I : Incidence D} {F : Skeleton I}
    {W : CertifiedFiniteWitness F} {M : MixedMotions D} (L : ChartLeafData W M)
    (hd : RationalPhase M.chart.delta)
    (hg : ∀ a : ℕ, a < W.witness.model.groups → RationalPhase (L.phase a)) :
    ∀ i, RationalPhase (motionPhase (D.motion i)) := by
  have hgroups : 2 ≤ W.witness.model.groups := W.witness.admissible.1.2.2.1
  have ht := L.sourceBase.rational (hg 0 (by omega))
  have hs := L.targetBase.rational (hg 1 (by omega))
  obtain ⟨h0,h1,h2⟩ := M.chart.rational_angles ht hs hd
  intro i
  rcases M.covers i with h | h | h
  · rw [h]; exact h0
  · rw [h]; exact h1
  · rw [h]; exact h2

theorem ChartLeafData.leaf_rational {D : Three} {I : Incidence D} {F : Skeleton I}
    {W : CertifiedFiniteWitness F} {M : MixedMotions D} (L : ChartLeafData W M)
    (hg : ∀ a : ℕ, a < W.witness.model.groups → RationalPhase (L.phase a))
    (i : Fin W.witness.model.leaves.length) :
    RationalPhase (physicalPhase (slotRay (W.witness.edgeOf i) (W.witness.encodeFlip i))) := by
  have hgroups : 2 ≤ W.witness.model.groups := W.witness.admissible.1.2.2.1
  have hi : (leafAt W.witness.model i).group < W.witness.model.groups :=
    (W.witness.admissible.1.2.2.2 _ (List.get_mem _ _)).2.2.2.2
  have hq : RationalPhase (L.offset i : ℝ) := ⟨_,rfl⟩
  have hr := (L.start i).rational (rational_add (hg _ hi) hq)
  have ht := L.sourceBase.rational (hg 0 (by omega))
  have hs := L.targetBase.rational (hg 1 (by omega))
  cases he : (W.witness.edgeOf i).1
  · have hr' := rational_sub hr ht
    simp [MixedMotions.chartRay,he] at hr'
    exact hr'
  · have hr' := rational_sub hr hs
    simp [MixedMotions.chartRay,he] at hr'
    have heps := rational_int_mul M.chart.epsilon hr'
    rcases M.chart.epsilonUnit with h | h <;> simpa [h] using heps

theorem KDirection.smul {K : Subfield ℝ} {v : Plane}
    (h : KDirection K v) (r : ℝ) : KDirection K (r • v) := by
  obtain ⟨t,w,he,hn,hm⟩ := h
  exact ⟨r*t,w,by rw [he,smul_smul],hn,hm⟩

theorem ChartLeafData.control {D : Three} {I : Incidence D} {F : Skeleton I}
    {W : CertifiedFiniteWitness F} {M : MixedMotions D} (L : ChartLeafData W M)
    (hd : RationalPhase M.chart.delta)
    (hg : ∀ a : ℕ, a < W.witness.model.groups → RationalPhase (L.phase a))
    (passLink : PassLeafLink W) :
    DirectionControl realCyclotomic W.witness.diagram := by
  constructor
  · intro i v hv j
    exact motion_mem_of_rational (D.motion i) (L.motion_rational hd hg i) v hv j
  · intro c p hp
    obtain ⟨i,_,r,hr⟩ := passLink c p hp
    rw [hr]
    exact (physicalPhase_direction _ (L.leaf_rational hg i)).smul r

/-- The event-free provider used by Delta and Zeta. -/
def ProjectionProvider : Prop :=
  ∀ {D : Three} {I : Incidence D} {F : Skeleton I}
    {B : FiniteBoundary F} {G : RetainedDiagram D} {O : Overlap G}
    (P : RetainedProvenance B G O) (K : Subfield ℝ) (h : DirectionControl K G),
    Nonempty (ProjectionProvenance P K h)

/-- Extra physical data required by the current common phase contract. -/
def PhysicalPhaseProvider : Prop :=
  ∀ (D : Three) (I : Incidence D), IncidenceGeometry I →
    ∀ (F : Skeleton I), Beta.SkeletonCertificate F → FiniteResidual F →
      ∀ W : CertifiedFiniteWitness F, Events W.witness.pairing →
        OrientedIncidence W ∧ PassLeafLink W ∧ ∃ M : MixedMotions D, Nonempty (ChartLeafData W M)

theorem certifiedPhaseData_of_physical (P : PhysicalPhaseProvider) : CertifiedPhaseData := by
  intro D I J F S hF W hE
  obtain ⟨H,_,M,⟨L⟩⟩ := P D I J F S hF W hE
  exact ⟨L.toActual H⟩

/-- Unlike the bare common phase type, this realization binds all the
phase values to the original motions and actual leaf/run directions. -/
structure PhaseRealization {D : Three} {I : Incidence D} {F : Skeleton I}
    (W : CertifiedFiniteWitness F) (A : ActualLeafPhases W.witness) where
  orientation : OrientedIncidence W
  mixed : MixedMotions D
  labels : ChartLeafData W mixed
  passLink : PassLeafLink W
  same : A = labels.toActual orientation

theorem projectionData_of_realization {D : Three} {I : Incidence D} {F : Skeleton I}
    {W : CertifiedFiniteWitness F} {A : ActualLeafPhases W.witness}
    (P : ProjectionProvider) (R : PhaseRealization W A)
    (hd : RationalPhase A.steps.delta)
    (hg : ∀ a : ℕ, a < W.witness.model.groups → RationalPhase (A.phase a)) :
    ∃ h : DirectionControl realCyclotomic W.witness.diagram,
      Nonempty (ProjectionProvenance W.provenance realCyclotomic h) := by
  rw [R.same] at hd hg
  let h := R.labels.control hd hg R.passLink
  exact ⟨h,P W.provenance realCyclotomic h⟩

/-- Direct composition retains the SAME realized phase certificate.
The Delta provider has no Events premise. -/
theorem certifiedEvent_of_physicalBridges (phase : PhysicalPhaseProvider)
    (projection : ProjectionProvider) : CertifiedEventContradiction := by
  intro D I J F S hF W hE
  obtain ⟨H,hpass,M,⟨L⟩⟩ := phase D I J F S hF W hE
  obtain ⟨hd,hg⟩ := (L.toActual H).rational hE
  let h := L.control hd hg hpass
  obtain ⟨P⟩ := projection W.provenance realCyclotomic h
  exact projection_contradiction_certified realCyclotomic_obstruction P


theorem physicalPhase_smul_pos (v : Plane) (r : ℝ) (hr : 0 < r) :
    physicalPhase (r • v) = physicalPhase v := by
  unfold physicalPhase planeComplex
  rw [map_smul,Complex.real_smul,Complex.arg_real_mul _ hr]

theorem physicalPhase_smul_offset (v : Plane) (hv : v ≠ 0)
    (r : ℝ) (hr : r ≠ 0) :
    ∃ q : ℚ, physicalPhase (r • v) = physicalPhase v + (q : ℝ) := by
  rcases lt_or_gt_of_ne hr with hn | hp
  · have he : r • v = (-r) • (-v) := by simp
    rw [he,physicalPhase_smul_pos _ _ (by linarith)]
    obtain ⟨k,hk⟩ := physicalPhase_neg v hv
    refine ⟨1+2*(k : ℚ),?_⟩
    rw [hk]
    push_cast
    ring
  · exact ⟨0,by simp [physicalPhase_smul_pos v r hp]⟩

theorem physicalPhase_smul_rational (v : Plane) (hv : v ≠ 0)
    (r : ℝ) (hr : r ≠ 0) (h : RationalPhase (physicalPhase v)) :
    RationalPhase (physicalPhase (r • v)) := by
  obtain ⟨q,hq⟩ := physicalPhase_smul_offset v hv r hr
  rw [hq]
  exact rational_add h ⟨q,rfl⟩

def phaseVector (x : ℝ) : Plane :=
  Real.cos (x*Real.pi) • unitVec 0 + Real.sin (x*Real.pi) • unitVec 1

theorem phaseVector_x (x : ℝ) : phaseVector x 0 = Real.cos (x*Real.pi) := by
  simp [phaseVector,unitVec]

theorem phaseVector_y (x : ℝ) : phaseVector x 1 = Real.sin (x*Real.pi) := by
  simp [phaseVector,unitVec]

theorem phaseVector_norm (x : ℝ) : ‖phaseVector x‖ = 1 := by
  have h := EuclideanSpace.real_norm_sq_eq (phaseVector x)
  rw [Fin.sum_univ_two,phaseVector_x,phaseVector_y] at h
  nlinarith [Real.sin_sq_add_cos_sq (x*Real.pi),norm_nonneg (phaseVector x)]

theorem phaseVector_nonzero (x : ℝ) : phaseVector x ≠ 0 := by
  intro he
  have h := phaseVector_norm x
  rw [he,norm_zero] at h
  norm_num at h

theorem phaseVector_phase (x : ℝ) : FullTurn x (physicalPhase (phaseVector x)) := by
  obtain ⟨hx,hy⟩ := physicalPhase_coordinates (phaseVector x)
  rw [phaseVector_norm,one_mul,phaseVector_x] at hx
  rw [phaseVector_norm,one_mul,phaseVector_y] at hy
  exact fullTurn_of_trig _ _ hx hy

theorem phaseVector_rational (q : ℚ) : RationalPhase (physicalPhase (phaseVector q)) :=
  (phaseVector_phase q).rational ⟨q,rfl⟩

private theorem phase_of_components (v : Plane) (hv : v ≠ 0)
    (q : ℚ) (r : ℝ)
    (hx : v 0 = r * Real.cos ((q : ℝ)*Real.pi))
    (hy : v 1 = r * Real.sin ((q : ℝ)*Real.pi)) :
    RationalPhase (physicalPhase v) := by
  have he : v = r • phaseVector q := by
    ext j
    fin_cases j
    · simpa [phaseVector_x] using hx
    · simpa [phaseVector_y] using hy
  have hr : r ≠ 0 := by
    intro h
    rw [h,zero_smul] at he
    exact hv he
  rw [he]
  exact physicalPhase_smul_rational _ (phaseVector_nonzero _) _ hr (phaseVector_rational q)

/-- The audited polygon row equations give rational physical angles, not
only algebraic slopes. Both possible traversals are allowed here. -/
theorem exterior_phase {c : Placement} {r : ℕ} {v w : Plane}
    (hv : OnExteriorRow c r v) (hw : OnExteriorRow c r w)
    (hne : w-v ≠ 0) : RationalPhase (physicalPhase (w-v)) := by
  have hhor (h : w 1 = v 1) : RationalPhase (physicalPhase (w-v)) := by
    apply phase_of_components _ hne 0 ((w-v) 0)
    · simp
    · simp [h]
  have hver (h : w 0 = v 0) : RationalPhase (physicalPhase (w-v)) := by
    apply phase_of_components _ hne (1/2) ((w-v) 1)
    · norm_num [h]
      rw [show (1/2 : ℝ)*Real.pi = Real.pi/2 by ring, Real.cos_pi_div_two]
      simp
    · norm_num
      rw [show (1/2 : ℝ)*Real.pi = Real.pi/2 by ring, Real.sin_pi_div_two]
      ring
  cases c
  · rcases hv.2 with ⟨hr,hvr⟩ | ⟨hr,hvr⟩ | ⟨hr,hvr⟩
    · subst r
      have hw' : w 1 = 0 := by simpa using hw.2
      exact hhor (hw'.trans hvr.symm)
    · subst r
      have hw' : w 1 = Real.sqrt 3*(2-w 0) := by simpa using hw.2
      apply phase_of_components _ hne (-1/3) (2*((w-v) 0))
      · push_cast
        rw [show (-1/3 : ℝ)*Real.pi = -(Real.pi/3) by ring,
          Real.cos_neg,Real.cos_pi_div_three]
        ring
      · push_cast
        rw [show (-1/3 : ℝ)*Real.pi = -(Real.pi/3) by ring,
          Real.sin_neg,Real.sin_pi_div_three]
        simp only [PiLp.sub_apply]
        nlinarith only [hvr,hw']
    · subst r
      have hw' : w 1 = Real.sqrt 3*w 0 := by simpa using hw.2
      apply phase_of_components _ hne (1/3) (2*((w-v) 0))
      · push_cast
        rw [show (1/3 : ℝ)*Real.pi = Real.pi/3 by ring,Real.cos_pi_div_three]
        ring
      · push_cast
        rw [show (1/3 : ℝ)*Real.pi = Real.pi/3 by ring,Real.sin_pi_div_three]
        simp only [PiLp.sub_apply]
        nlinarith only [hvr,hw']
  · rcases hv.2 with ⟨hr,hvr⟩ | ⟨hr,hvr⟩ | ⟨hr,hvr⟩ | ⟨hr,hvr⟩
    · subst r
      have hw' : w 1 = 0 := by simpa using hw.2
      exact hhor (hw'.trans hvr.symm)
    · subst r
      have hw' : w 0 = equalAreaSide := by simpa using hw.2
      exact hver (hw'.trans hvr.symm)
    · subst r
      have hw' : w 1 = equalAreaSide := by simpa using hw.2
      exact hhor (hw'.trans hvr.symm)
    · subst r
      have hw' : w 0 = 0 := by simpa using hw.2
      exact hver (hw'.trans hvr.symm)

def leafRay {D : Three} {I : Incidence D} {F : Skeleton I}
    (W : CertifiedFiniteWitness F) (i : Fin W.witness.model.leaves.length) : Plane :=
  slotRay (W.witness.edgeOf i) (W.witness.encodeFlip i)

theorem leafRay_nonzero {D : Three} {I : Incidence D} {F : Skeleton I}
    (W : CertifiedFiniteWitness F) (i : Fin W.witness.model.leaves.length) :
    leafRay W i ≠ 0 := slotRay_nonzero _ _

theorem exterior_leaf_phase {D : Three} {I : Incidence D} {F : Skeleton I}
    (W : CertifiedFiniteWitness F) (i : Fin W.witness.model.leaves.length)
    (hr : (leafAt W.witness.model i).row < 7) :
    RationalPhase (physicalPhase (leafRay W i)) :=
  exterior_phase (W.exteriorRow i hr (W.witness.encodeFlip i))
    (W.exteriorRow i hr (!W.witness.encodeFlip i)) (leafRay_nonzero W i)

theorem internal_leaf_parallel {D : Three} {I : Incidence D} {F : Skeleton I}
    (W : CertifiedFiniteWitness F) (i j : Fin W.witness.model.leaves.length)
    (hr : 7 ≤ (leafAt W.witness.model i).row)
    (he : (leafAt W.witness.model i).row = (leafAt W.witness.model j).row) :
    ∃ t : ℝ, t ≠ 0 ∧ leafRay W j = t • leafRay W i := by
  obtain ⟨_,v,w,hvw,h⟩ := W.internalRun i j hr he
  obtain ⟨⟨a,ha⟩,⟨b,hb⟩⟩ := h (W.witness.encodeFlip i)
  obtain ⟨⟨a',ha'⟩,_⟩ := h (!W.witness.encodeFlip i)
  obtain ⟨_,⟨d,hd⟩⟩ := h (W.witness.encodeFlip j)
  obtain ⟨_,⟨d',hd'⟩⟩ := h (!W.witness.encodeFlip j)
  have hi : leafRay W i = (a'-a) • (w-v) := by
    unfold leafRay slotRay
    rw [ha,ha',sub_smul]
    abel
  have hj : leafRay W j = (d'-d) • (w-v) := by
    unfold leafRay slotRay
    rw [hd,hd',sub_smul]
    abel
  have hn : a'-a ≠ 0 := by
    intro hzero
    rw [hzero,zero_smul] at hi
    exact leafRay_nonzero W i hi
  have hn' : d'-d ≠ 0 := by
    intro hzero
    rw [hzero,zero_smul] at hj
    exact leafRay_nonzero W j hj
  refine ⟨(d'-d)/(a'-a),div_ne_zero hn' hn,?_⟩
  rw [hi,hj,smul_smul,div_mul_cancel₀ _ hn]

/-- Same-group internal leaves have phase difference rational in the
same chart, proved from the common actual run rather than its row index alone. -/
theorem internal_group_offset {D : Three} {I : Incidence D} {F : Skeleton I}
    (W : CertifiedFiniteWitness F) (M : MixedMotions D)
    (i j : Fin W.witness.model.leaves.length)
    (hg : (leafAt W.witness.model i).group = (leafAt W.witness.model j).group)
    (h2 : 2 ≤ (leafAt W.witness.model i).group) :
    ∃ q : ℚ, M.chartRay (W.witness.edgeOf j) (W.witness.encodeFlip j) =
      M.chartRay (W.witness.edgeOf i) (W.witness.encodeFlip i) + (q : ℝ) := by
  have hi := GeneratorPlan.rowGroup W.plan i
  have hj := GeneratorPlan.rowGroup W.plan j
  have hi' : 7 ≤ (leafAt W.witness.model i).row ∧
      (leafAt W.witness.model i).group = (leafAt W.witness.model i).row - 5 := by
    rcases hi with hi | hi | hi <;> omega
  have hj' : 7 ≤ (leafAt W.witness.model j).row ∧
      (leafAt W.witness.model j).group = (leafAt W.witness.model j).row - 5 := by
    rcases hj with hj | hj | hj <;> omega
  obtain ⟨r,hr,he⟩ := internal_leaf_parallel W i j hi'.1 (by omega)
  have hc := same_group_placement W i j hg
  obtain ⟨q,hq⟩ := physicalPhase_smul_offset (leafRay W i) (leafRay_nonzero W i) r hr
  rw [← he] at hq
  change physicalPhase (slotRay (W.witness.edgeOf j) (W.witness.encodeFlip j)) =
    physicalPhase (slotRay (W.witness.edgeOf i) (W.witness.encodeFlip i)) + (q : ℝ) at hq
  unfold MixedMotions.chartRay
  rw [← hc]
  cases h : (W.witness.edgeOf i).1
  · exact ⟨q,by rw [hq]; ring⟩
  · refine ⟨(M.chart.epsilon : ℚ)*q,?_⟩
    rw [hq]
    push_cast
    ring


/-- Actual geometric alignment required for the equal-row Half offset.
Unlike a phase equation, this is simply positive proportionality of
the two actual leaf vectors in the source placement. -/
def ExteriorAligned {D : Three} {I : Incidence D} {F : Skeleton I}
    (W : CertifiedFiniteWitness F) : Prop :=
  ∀ i j : Fin W.witness.model.leaves.length,
    (leafAt W.witness.model i).group = 0 →
    (leafAt W.witness.model j).group = 0 →
    (leafAt W.witness.model i).row = (leafAt W.witness.model j).row →
    ∃ t : ℝ, 0 < t ∧ leafRay W j = t • leafRay W i


/-- Canonical base phases: the horizontal exterior chart shifts, and one
actual encoded leaf for each nonempty internal direction group. -/
def groupPhase {D : Three} {I : Incidence D} {F : Skeleton I}
    (W : CertifiedFiniteWitness F) (M : MixedMotions D) (a : ℕ) : ℝ := by
  classical
  exact if a = 0 then M.chart.t else if a = 1 then M.chart.s else
    if h : ∃ i : Fin W.witness.model.leaves.length,
        (leafAt W.witness.model i).group = a then
      M.chartRay (W.witness.edgeOf (Classical.choose h)) (W.witness.encodeFlip (Classical.choose h))
    else 0

theorem groupOffset_exists {D : Three} {I : Incidence D} {F : Skeleton I}
    (W : CertifiedFiniteWitness F) (M : MixedMotions D)
    (i : Fin W.witness.model.leaves.length) :
    ∃ q : ℚ, M.chartRay (W.witness.edgeOf i) (W.witness.encodeFlip i) =
      groupPhase W M (leafAt W.witness.model i).group + (q : ℝ) := by
  classical
  let a := (leafAt W.witness.model i).group
  change ∃ q : ℚ, _ = groupPhase W M a + (q : ℝ)
  by_cases h0 : a = 0
  · have hrow := GeneratorPlan.rowGroup W.plan i
    have hrow' : (leafAt W.witness.model i).row < 7 := by
      change (leafAt W.witness.model i).group = 0 at h0
      rcases hrow with h | h | h <;> omega
    have hs := leaf_group_source W i h0
    obtain ⟨q,hq⟩ := exterior_leaf_phase W i hrow'
    refine ⟨q,?_⟩
    unfold groupPhase MixedMotions.chartRay
    rw [if_pos h0,hs]
    change physicalPhase (leafRay W i) + M.chart.t = M.chart.t + (q : ℝ)
    rw [hq]
    ring
  · by_cases h1 : a = 1
    · have hrow := GeneratorPlan.rowGroup W.plan i
      have hrow' : (leafAt W.witness.model i).row < 7 := by
        change (leafAt W.witness.model i).group = 1 at h1
        rcases hrow with h | h | h <;> omega
      have hs := leaf_group_target W i h1
      obtain ⟨q,hq⟩ := exterior_leaf_phase W i hrow'
      refine ⟨(M.chart.epsilon : ℚ)*q,?_⟩
      unfold groupPhase MixedMotions.chartRay
      rw [if_neg h0,if_pos h1,hs]
      change (M.chart.epsilon : ℝ)*physicalPhase (leafRay W i)+M.chart.s =
        M.chart.s + (((M.chart.epsilon : ℚ)*q : ℚ) : ℝ)
      rw [hq]
      push_cast
      ring
    · have he : ∃ j : Fin W.witness.model.leaves.length,
          (leafAt W.witness.model j).group = a := ⟨i,rfl⟩
      have hg := Classical.choose_spec he
      have h2 : 2 ≤ (leafAt W.witness.model (Classical.choose he)).group := by omega
      obtain ⟨q,hq⟩ := internal_group_offset W M (Classical.choose he) i hg h2
      refine ⟨q,?_⟩
      unfold groupPhase
      rw [if_neg h0,if_neg h1,dif_pos he]
      exact hq

def groupOffset {D : Three} {I : Incidence D} {F : Skeleton I}
    (W : CertifiedFiniteWitness F) (M : MixedMotions D)
    (i : Fin W.witness.model.leaves.length) : ℚ :=
  Classical.choose (groupOffset_exists W M i)

theorem groupOffset_eq {D : Three} {I : Incidence D} {F : Skeleton I}
    (W : CertifiedFiniteWitness F) (M : MixedMotions D)
    (i : Fin W.witness.model.leaves.length) :
    M.chartRay (W.witness.edgeOf i) (W.witness.encodeFlip i) =
      groupPhase W M (leafAt W.witness.model i).group + (groupOffset W M i : ℝ) :=
  Classical.choose_spec (groupOffset_exists W M i)

theorem groupOffset_half {D : Three} {I : Incidence D} {F : Skeleton I}
    {W : CertifiedFiniteWitness F} (M : MixedMotions D) (H : ExteriorAligned W)
    (i j : Fin W.witness.model.leaves.length)
    (hi : (leafAt W.witness.model i).group = 0)
    (hj : (leafAt W.witness.model j).group = 0)
    (hr : (leafAt W.witness.model i).row = (leafAt W.witness.model j).row) :
    groupOffset W M j = groupOffset W M i := by
  obtain ⟨t,ht,he⟩ := H i j hi hj hr
  have hp : physicalPhase (leafRay W j) = physicalPhase (leafRay W i) := by
    rw [he,physicalPhase_smul_pos _ _ ht]
  have hchart : M.chartRay (W.witness.edgeOf j) (W.witness.encodeFlip j) =
      M.chartRay (W.witness.edgeOf i) (W.witness.encodeFlip i) := by
    unfold MixedMotions.chartRay
    rw [leaf_group_source W i hi,leaf_group_source W j hj]
    change physicalPhase (leafRay W j) + M.chart.t = physicalPhase (leafRay W i) + M.chart.t
    rw [hp]
  have h1 := groupOffset_eq W M i
  have h2 := groupOffset_eq W M j
  rw [hi] at h1
  rw [hj,hchart] at h2
  have hq : (groupOffset W M j : ℝ) = (groupOffset W M i : ℝ) := by linarith only [h1,h2]
  exact_mod_cast hq

/-- No phase variables or offsets are assumed here. They are constructed
from the actual group/row geometry and the actual chart. -/
def chartLeafData {D : Three} {I : Incidence D} {F : Skeleton I}
    (W : CertifiedFiniteWitness F) (M : MixedMotions D)
    (H : ExteriorAligned W) : ChartLeafData W M where
  phase := groupPhase W M
  offset := groupOffset W M
  start i := ⟨0,by simpa using groupOffset_eq W M i⟩
  halfOffset i hi hj hr := groupOffset_half M H i _ hi hj hr
  sourceBase := ⟨0,by simp [groupPhase]⟩
  targetBase := ⟨0,by simp [groupPhase]⟩

/-- Outstanding incidence statements are low-level physical statements.
No rationality, pairing equation or field obstruction is assumed. -/
def PhysicalIncidenceProvider : Prop :=
  ∀ (D : Three) (I : Incidence D), IncidenceGeometry I →
    ∀ (F : Skeleton I), Beta.SkeletonCertificate F → FiniteResidual F →
      ∀ W : CertifiedFiniteWitness F,
        OrientedIncidence W ∧ ExteriorAligned W ∧ PassLeafLink W

theorem physicalPhaseProvider_of_incidence (P : PhysicalIncidenceProvider) :
    PhysicalPhaseProvider := by
  intro D I J F S hF W hE
  obtain ⟨H,E,L⟩ := P D I J F S hF W
  obtain ⟨M⟩ := mixedMotions_of_anchor H hE.2.1
  exact ⟨H,L,M,⟨chartLeafData W M E⟩⟩

theorem certifiedPhaseData (P : PhysicalIncidenceProvider) : CertifiedPhaseData :=
  certifiedPhaseData_of_physical (physicalPhaseProvider_of_incidence P)

/-- Common CertifiedProjectionData quantifies over arbitrary phase records.
To use it without changing the shared contract, a realization of that
record is an additional explicit proof input. -/
def RealizationProvider : Prop :=
  ∀ (D : Three) (I : Incidence D), IncidenceGeometry I →
    ∀ (F : Skeleton I), Beta.SkeletonCertificate F → FiniteResidual F →
      ∀ (W : CertifiedFiniteWitness F) (A : ActualLeafPhases W.witness),
        RationalPhase A.steps.delta →
        (∀ a : ℕ, a < W.witness.model.groups → RationalPhase (A.phase a)) →
        Nonempty (PhaseRealization W A)

theorem certifiedProjectionData (R : RealizationProvider) (P : ProjectionProvider) :
    CertifiedProjectionData := by
  intro D I J F S hF W A hd hg
  obtain ⟨A'⟩ := R D I J F S hF W A hd hg
  exact projectionData_of_realization P A' hd hg

theorem certifiedEvent (H : PhysicalIncidenceProvider) (R : RealizationProvider)
    (P : ProjectionProvider) : CertifiedEventContradiction :=
  certifiedEvent_of_bridges (certifiedPhaseData H) (certifiedProjectionData R P)

/-- The direct version avoids the universally quantified realization
problem: it preserves the very certificate constructed in the phase step. -/
theorem certifiedEvent_of_incidence (H : PhysicalIncidenceProvider)
    (P : ProjectionProvider) : CertifiedEventContradiction :=
  certifiedEvent_of_physicalBridges (physicalPhaseProvider_of_incidence H) P


/-- A genuine pass carrier is represented by a unique-edge parent path,
with the original two physical endpoints. No orientation hypothesis or
finite event is needed for this statement. -/
theorem passCarrier_retainedEdge {D : Three} {I : Incidence D} {F : Skeleton I}
    (W : CertifiedFiniteWitness F) (c : Placement) (v w : Plane)
    (h : (v,w) ∈ W.witness.diagram.passCarrier c) :
    ∃ e : Fin W.witness.diagram.edgeCount,
      W.boundary.selected (W.provenance.edgeParent e) = true ∧
      W.witness.diagram.placedVertex c e false = v ∧
      W.witness.diagram.placedVertex c e true = w := by
  obtain ⟨p,hp,hv,hw,_⟩ := (W.provenance.passCarrierExact c v w).mp h
  have hl := W.provenance.selectedPath p hp
  have hex : ∃ e, W.provenance.parentPath p = [e] := by
    cases he : W.provenance.parentPath p with
    | nil => simp [he] at hl
    | cons e es =>
      cases es with
      | nil => exact ⟨e,rfl⟩
      | cons f fs => simp [he] at hl
  obtain ⟨e,he⟩ := hex
  have hparent : W.provenance.edgeParent e = p :=
    (W.provenance.parentExact e p).mp (by simp [he])
  have ho := W.provenance.ownerExact e
  rw [hparent] at ho
  have hstart := W.provenance.pathStart p e (by simp [he])
  have hfinish := W.provenance.pathFinish p e (by simp [he])
  refine ⟨e,by rw [hparent]; exact hp,?_,?_⟩
  · rw [hv]
    cases c
    · rw [(W.witness.diagram.coordinates e false).1]
      change W.witness.diagram.vertex (W.witness.diagram.endpoint e false) =
        (W.boundary.arc p).arc.start
      exact hstart
    · simpa only [Beta.placementMotion, (W.witness.diagram.coordinates e false).2, ho] using
        congrArg (D.motion (W.boundary.arc p).owner) hstart
  · rw [hw]
    cases c
    · rw [(W.witness.diagram.coordinates e true).1]
      change W.witness.diagram.vertex (W.witness.diagram.endpoint e true) =
        (W.boundary.arc p).arc.finish
      exact hfinish
    · simpa only [Beta.placementMotion, (W.witness.diagram.coordinates e true).2, ho] using
        congrArg (D.motion (W.boundary.arc p).owner) hfinish

/-- If the actual occurrence of a pass carrier is an overlap leaf, the
witness's exhaustive leaf enumeration supplies its direction directly.
The sign of encodeFlip changes only the real scale. -/
theorem passLeafLink_of_fixedPass {D : Three} {I : Incidence D} {F : Skeleton I}
    (W : CertifiedFiniteWitness F)
    (hfixed : ∀ c (e : Fin W.witness.diagram.edgeCount),
      (W.witness.diagram.placedVertex c e false,
        W.witness.diagram.placedVertex c e true) ∈ W.witness.diagram.passCarrier c →
      W.witness.overlap.twin (c,e) = (c,e)) : PassLeafLink W := by
  rintro c ⟨v,w⟩ h
  obtain ⟨e,_,hv,hw⟩ := passCarrier_retainedEdge W c v w h
  have hfix := hfixed c e (by rw [hv,hw]; exact h)
  obtain ⟨i,hi⟩ := (W.witness.allLeaves (c,e)).mp hfix
  refine ⟨i,congrArg Prod.fst hi,?_⟩
  cases hb : W.witness.encodeFlip i
  · refine ⟨1,?_⟩
    simp [leafRay,slotRay,hb,hi,hv,hw]
  · refine ⟨-1,?_⟩
    simp [leafRay,slotRay,hb,hi,hv,hw,neg_sub]

/-- Rationality propagates along a genuine congruence step in either
direction; the arbitrary length of the edge does not enter. -/
theorem physicalPhase_motion_iff (f : Plane ≃ᵢ Plane) (v : Plane)
    (hv : v ≠ 0) (hm : RationalPhase (motionPhase f)) :
    RationalPhase (physicalPhase (linearPart f v)) ↔
      RationalPhase (physicalPhase v) := by
  obtain ⟨k,hk⟩ := physicalPhase_motion f v hv
  have h2k : RationalPhase (2*(k : ℝ)) := ⟨2*(k : ℚ),by push_cast; rfl⟩
  constructor
  · intro h
    have he : (motionHand f : ℝ)*physicalPhase v =
        physicalPhase (linearPart f v) - motionPhase f - 2*(k : ℝ) := by
      rw [hk]
      ring
    have h' := rational_sub (rational_sub h hm) h2k
    rw [← he] at h'
    have h'' := rational_int_mul (motionHand f) h'
    rcases motionHand_unit f with hs | hs <;> simpa [hs] using h''
  · intro h
    exact (show FullTurn (motionPhase f + (motionHand f : ℝ)*physicalPhase v)
      (physicalPhase (linearPart f v)) from ⟨k,hk⟩).rational
      (rational_add hm (rational_int_mul (motionHand f) h))

/-- All actual slot rays visited by a leaf path inherit rationality once
the three original motion phases are rational. This also handles a pass
carrier reached inside a path, even if it is not itself a leaf. -/
theorem pathPhase_rational {D : Three} {G : RetainedDiagram D} {O : Overlap G}
    (P : EdgePath O) (hm : ∀ i, RationalPhase (motionPhase (D.motion i)))
    (b : Bool) (h0 : RationalPhase (physicalPhase (slotRay (P.edge 0) b)))
    (j : ℕ) (hj : j ≤ P.length) :
    RationalPhase (physicalPhase (slotRay (P.edge j) (P.bit j b))) := by
  induction j with
  | zero => simpa only [P.initialBit] using h0
  | succ j ih =>
    have hlt : j < P.length := by omega
    have hp := ih (by omega)
    rw [pathRay_step P j b hlt]
    by_cases he : j % 2 = 0
    · rw [if_pos he]
      let f := D.motion (G.owner (P.edge j).2)
      let v := slotRay (P.edge j) (P.bit j b)
      by_cases hc : (P.edge j).1 = .source
      · rw [if_pos hc]
        exact (physicalPhase_motion_iff f v (slotRay_nonzero _ _) (hm _)).mpr hp
      · rw [if_neg hc]
        let u := (linearPart f).symm v
        have hu : u ≠ 0 := by
          intro hu
          have hh : linearPart f u = v := LinearIsometryEquiv.apply_symm_apply _ _
          rw [hu,map_zero] at hh
          exact slotRay_nonzero _ _ hh.symm
        have hh : linearPart f u = v := LinearIsometryEquiv.apply_symm_apply _ _
        apply (physicalPhase_motion_iff f u hu (hm _)).mp
        rw [hh]
        exact hp
    · rw [if_neg he]
      exact hp


/-- The phase bridge requires orientation and exterior ordering only.
Genuine pass directions are needed later, at the projection stage. -/
def PhaseGeometryProvider : Prop :=
  ∀ (D : Three) (I : Incidence D), IncidenceGeometry I →
    ∀ (F : Skeleton I), Beta.SkeletonCertificate F → FiniteResidual F →
      ∀ W : CertifiedFiniteWitness F, OrientedIncidence W ∧ ExteriorAligned W

theorem certifiedPhaseData_of_orientation (P : PhaseGeometryProvider) :
    CertifiedPhaseData := by
  intro D I J F S hF W hE
  obtain ⟨H,E⟩ := P D I J F S hF W
  obtain ⟨M⟩ := mixedMotions_of_anchor H hE.2.1
  exact ⟨(chartLeafData W M E).toActual H⟩

/-- A pass carrier need not be a terminal leaf: reaching its actual
retained occurrence from any leaf suffices for the direction proof. -/
def PassPathReachability {D : Three} {I : Incidence D} {F : Skeleton I}
    (W : CertifiedFiniteWitness F) : Prop :=
  ∀ c (e : Fin W.witness.diagram.edgeCount),
    (W.witness.diagram.placedVertex c e false,
      W.witness.diagram.placedVertex c e true) ∈ W.witness.diagram.passCarrier c →
    ∃ (i : Fin W.witness.model.leaves.length) (j : ℕ),
      j ≤ (W.witness.path i).length ∧ (W.witness.path i).edge j = (c,e)

theorem ChartLeafData.control_of_passPaths {D : Three} {I : Incidence D} {F : Skeleton I}
    {W : CertifiedFiniteWitness F} {M : MixedMotions D} (L : ChartLeafData W M)
    (hd : RationalPhase M.chart.delta)
    (hg : ∀ a : ℕ, a < W.witness.model.groups → RationalPhase (L.phase a))
    (reach : PassPathReachability W) : DirectionControl realCyclotomic W.witness.diagram := by
  have hm := L.motion_rational hd hg
  constructor
  · intro i v hv j
    exact motion_mem_of_rational (D.motion i) (hm i) v hv j
  · rintro c ⟨v,w⟩ hp
    obtain ⟨e,_,hv,hw⟩ := passCarrier_retainedEdge W c v w hp
    obtain ⟨i,j,hj,he⟩ := reach c e (by rw [hv,hw]; exact hp)
    have hstart : RationalPhase (physicalPhase
        (slotRay ((W.witness.path i).edge 0) (W.witness.encodeFlip i))) := by
      rw [W.witness.pathStart]
      exact L.leaf_rational hg i
    have hr := pathPhase_rational (W.witness.path i) hm (W.witness.encodeFlip i) hstart j hj
    rw [he] at hr
    have hdir := physicalPhase_direction _ hr
    cases hb : (W.witness.path i).bit j (W.witness.encodeFlip i) with
    | false => simpa [slotRay,hb,hv,hw] using hdir
    | true => simpa [slotRay,hb,hv,hw,neg_sub] using hdir.smul (-1)

def PassPathProvider : Prop :=
  ∀ (D : Three) (I : Incidence D), IncidenceGeometry I →
    ∀ (F : Skeleton I), Beta.SkeletonCertificate F → FiniteResidual F →
      ∀ W : CertifiedFiniteWitness F, PassPathReachability W

/-- Direct composition using the constructed physical certificate and
path-reachable genuine pass carriers. No abstract realization provider
or finite model evaluation enters this proof. -/
theorem certifiedEvent_of_passPaths (H : PhaseGeometryProvider)
    (R : PassPathProvider) (P : ProjectionProvider) : CertifiedEventContradiction := by
  intro D I J F S hF W hE
  obtain ⟨O,E⟩ := H D I J F S hF W
  obtain ⟨M⟩ := mixedMotions_of_anchor O hE.2.1
  let L := chartLeafData W M E
  obtain ⟨hd,hg⟩ := (L.toActual O).rational hE
  let h := L.control_of_passPaths hd hg (R D I J F S hF W)
  obtain ⟨A⟩ := P W.provenance realCyclotomic h
  exact projection_contradiction_certified realCyclotomic_obstruction A

end CurvedDudeney.Zeta
