import CurvedDudeney.Finite

set_option autoImplicit false
noncomputable section
namespace CurvedDudeney.Zeta

/-- Angle units are pi, so integer multiples of 2 are full turns. -/
def RationalPhase (x : ℝ) : Prop := ∃ q : ℚ, x = (q : ℝ)

theorem half_rational (delta : ℝ) (n k : ℤ)
    (h : 1 = (n : ℝ) * delta + 2 * (k : ℝ)) : RationalPhase delta := by
  have hn : n ≠ 0 := by
    intro hz
    subst n
    have hk : (1 : ℝ) = 2 * (k : ℝ) := by simpa using h
    have hk' : (1 : ℤ) = 2 * k := by exact_mod_cast hk
    omega
  have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast hn
  refine ⟨(1 - 2 * (k : ℚ)) / (n : ℚ), ?_⟩
  push_cast
  apply (eq_div_iff hnR).2
  linarith

theorem anchor_rational (x delta : ℝ) (q q' : ℚ) (n k : ℤ)
    (hd : RationalPhase delta)
    (h : x + (q' : ℝ) = -(x + (q : ℝ)) + (n : ℝ) * delta + 2 * (k : ℝ)) :
    RationalPhase x := by
  obtain ⟨d, rfl⟩ := hd
  refine ⟨(-(q + q') + (n : ℚ) * d + 2 * (k : ℚ)) / 2, ?_⟩
  push_cast
  linarith

theorem transport_rational (x y delta : ℝ) (q q' : ℚ) (eta n k z : ℤ)
    (hx : RationalPhase x) (hd : RationalPhase delta)
    (h : y + (q' : ℝ) + (z : ℝ) =
      (eta : ℝ) * (x + (q : ℝ)) + (n : ℝ) * delta + 2 * (k : ℝ)) :
    RationalPhase y := by
  obtain ⟨r, rfl⟩ := hx
  obtain ⟨d, rfl⟩ := hd
  refine ⟨(eta : ℚ) * (r + q) + (n : ℚ) * d + 2 * (k : ℚ) - q' - (z : ℚ), ?_⟩
  push_cast
  linarith

def endpointShift {M : Model} (P : Pairing M) (i : Fin M.leaves.length) : ℤ :=
  if P.reverseEnds i then 1 else 0

/-- The algebraic phase equation for the SAME pairing. Its actual derivation
requires the oriented slot transport of the finite witness, not just a model.
The sign fields are the consequences of the determinant parity computation. -/
structure PhaseEquations {M : Model} (P : Pairing M) where
  phase : ℕ → ℝ
  offset : Fin M.leaves.length → ℚ
  delta : ℝ
  eta : Fin M.leaves.length → ℤ
  n : Fin M.leaves.length → ℤ
  k : Fin M.leaves.length → ℤ
  signs : ∀ i, eta i = 1 ∨ eta i = -1
  equation : ∀ i,
    phase (leafAt M (P.mate i)).group + (offset (P.mate i) : ℝ) +
      (endpointShift P i : ℝ) =
      (eta i : ℝ) * (phase (leafAt M i).group + (offset i : ℝ)) +
      (n i : ℝ) * delta + 2 * (k i : ℝ)
  halfOffset : ∀ i, (leafAt M i).group = 0 →
    (leafAt M (P.mate i)).group = 0 →
    (leafAt M i).row = (leafAt M (P.mate i)).row →
    offset (P.mate i) = offset i
  reverseSame : ∀ i, (leafAt M i).group = (leafAt M (P.mate i)).group →
    P.reverseEnds i = true → eta i = 1
  forwardSame : ∀ i, (leafAt M i).group = (leafAt M (P.mate i)).group →
    P.reverseEnds i = false → eta i = -1

theorem PhaseEquations.rational {M : Model} {P : Pairing M}
    (Q : PhaseEquations P) (hM : M.WellFormed) (hE : Events P) :
    RationalPhase Q.delta ∧ ∀ a : ℕ, a < M.groups → RationalPhase (Q.phase a) := by
  obtain ⟨⟨i, hi, hj, hr, hb⟩, ⟨j, hja, hsame, hbj⟩, hconn⟩ := hE
  have hsamei : (leafAt M i).group = (leafAt M (P.mate i)).group := hi.trans hj.symm
  have ei := Q.equation i
  simp only [hi, hj, Q.halfOffset i hi hj hr, Q.reverseSame i hsamei hb] at ei
  norm_num [endpointShift, hb] at ei
  have hd : RationalPhase Q.delta := half_rational Q.delta (Q.n i) (Q.k i) (by linarith)
  have ej := Q.equation j
  rw [← hsame, Q.forwardSame j hsame hbj] at ej
  norm_num [endpointShift, hbj] at ej
  have ha : RationalPhase (Q.phase (leafAt M j).group) :=
    anchor_rational (Q.phase (leafAt M j).group) Q.delta (Q.offset j)
      (Q.offset (P.mate j)) (Q.n j) (Q.k j) hd (by linarith only [ej])
  have haBound : (leafAt M j).group < M.groups :=
    lt_of_lt_of_le hja hM.2.2.1
  have step : ∀ a b : ℕ, GroupEdge P a b →
      RationalPhase (Q.phase a) → RationalPhase (Q.phase b) := by
    intro a b hab hx
    obtain ⟨e, he, he'⟩ := hab
    have eq := Q.equation e
    rw [he, he'] at eq
    exact transport_rational _ _ _ _ _ _ _ _ _ hx hd eq
  refine ⟨hd, ?_⟩
  intro a ha'
  have path := hconn (leafAt M j).group a haBound ha'
  clear ha'
  induction path with
  | refl => exact ha
  | tail _ edge ih => exact step _ _ edge ih


/-- A lifted angle relation modulo 2π, in units of π. The sign remains
an explicit integer so that endpoint parity is not lost in composition. -/
def RayRelation (delta : ℝ) (eta : ℤ) (x y : ℝ) : Prop :=
  ∃ n k : ℤ, y = (eta : ℝ) * x + (n : ℝ) * delta + 2 * (k : ℝ)

theorem RayRelation.trans {delta : ℝ} {eta eta' : ℤ} {x y z : ℝ}
    (h : RayRelation delta eta x y) (h' : RayRelation delta eta' y z) :
    RayRelation delta (eta' * eta) x z := by
  obtain ⟨n,k,hy⟩ := h
  obtain ⟨n',k',hz⟩ := h'
  refine ⟨eta' * n + n', eta' * k + k', ?_⟩
  rw [hz, hy]
  push_cast
  ring

theorem RayRelation.refl (delta x : ℝ) : RayRelation delta 1 x x :=
  ⟨0,0,by simp⟩

theorem RayRelation.symm_one {delta x y : ℝ}
    (h : RayRelation delta 1 x y) : RayRelation delta 1 y x := by
  obtain ⟨n,k,h⟩ := h
  refine ⟨-n,-k,?_⟩
  push_cast at h ⊢
  linarith

/-- Ray data on actual slots, after the two placement chart changes.
The equations refer to the actual congruence and overlap involutions. -/
structure RaySteps {D : Three} {G : RetainedDiagram D} (O : Overlap G) where
  delta : ℝ
  ray : Occurrence G → Bool → ℝ
  sign : Fin 3 → ℤ
  signUnit : ∀ i, sign i = 1 ∨ sign i = -1
  congruence : ∀ e b,
    RayRelation delta (sign (G.owner e.2)) (ray e b) (ray (congruent e) b)
  overlap : ∀ e b, O.twin e ≠ e →
    RayRelation delta 1 (ray e b) (ray (O.twin e) (if O.flip e then !b else b))

def RaySteps.pathSign {D : Three} {G : RetainedDiagram D} {O : Overlap G}
    (A : RaySteps O) (P : EdgePath O) : ℕ → ℤ
  | 0 => 1
  | j+1 => (if j % 2 = 0 then A.sign (G.owner (P.edge j).2) else 1) *
      A.pathSign P j

theorem RaySteps.pathSign_unit {D : Three} {G : RetainedDiagram D} {O : Overlap G}
    (A : RaySteps O) (P : EdgePath O) (j : ℕ) :
    A.pathSign P j = 1 ∨ A.pathSign P j = -1 := by
  induction j with
  | zero => exact Or.inl rfl
  | succ j ih =>
    by_cases h : j % 2 = 0
    · rw [pathSign, if_pos h]
      rcases A.signUnit (G.owner (P.edge j).2) with ha | ha <;>
        rcases ih with hi | hi <;> simp [ha, hi]
    · simpa only [pathSign, if_neg h, one_mul] using ih

/-- Compose the chart relations along the actual alternating path, using
its slot transport and not a freely chosen pairing equation. -/
theorem RaySteps.path_relation {D : Three} {G : RetainedDiagram D} {O : Overlap G}
    (A : RaySteps O) (P : EdgePath O) (b : Bool) (j : ℕ) (hj : j ≤ P.length) :
    RayRelation A.delta (A.pathSign P j) (A.ray (P.edge 0) b)
      (A.ray (P.edge j) (P.bit j b)) := by
  induction j with
  | zero =>
    rw [P.initialBit]
    exact RayRelation.refl _ _
  | succ j ih =>
    have hj' : j < P.length := by omega
    have hstep := P.step j hj'
    have hbit := P.bitStep j b hj'
    have hprev := ih (by omega)
    by_cases he : j % 2 = 0
    · rw [if_pos he] at hstep hbit
      rw [hstep, hbit, pathSign, if_pos he]
      exact hprev.trans (A.congruence (P.edge j) (P.bit j b))
    · rw [if_neg he] at hstep hbit
      rw [hstep, hbit, pathSign, if_neg he]
      have hnon := P.interiorNotLeaf j (by omega) hj'
      exact hprev.trans (A.overlap (P.edge j) (P.bit j b) hnon)

/-- The leaf phases are attached to W's actual oriented slots. The
same-placement parity certificates are separate geometric inputs. -/
structure ActualLeafPhases {D : Three} {models : List Model} (W : FiniteWitness D models) where
  steps : RaySteps W.overlap
  phase : ℕ → ℝ
  offset : Fin W.model.leaves.length → ℚ
  leaf : ∀ i b, RayRelation steps.delta 1
    (phase (leafAt W.model i).group + (offset i : ℝ) + (if b then 1 else 0))
    (steps.ray (W.edgeOf i) (if W.encodeFlip i then !b else b))
  halfOffset : ∀ i, (leafAt W.model i).group = 0 →
    (leafAt W.model (W.pairing.mate i)).group = 0 →
    (leafAt W.model i).row = (leafAt W.model (W.pairing.mate i)).row →
    offset (W.pairing.mate i) = offset i
  reverseSame : ∀ i, (leafAt W.model i).group = (leafAt W.model (W.pairing.mate i)).group →
    W.pairing.reverseEnds i = true → steps.pathSign (W.path i) (W.path i).length = 1
  forwardSame : ∀ i, (leafAt W.model i).group = (leafAt W.model (W.pairing.mate i)).group →
    W.pairing.reverseEnds i = false → steps.pathSign (W.path i) (W.path i).length = -1

theorem ActualLeafPhases.relation {D : Three} {models : List Model} {W : FiniteWitness D models}
    (A : ActualLeafPhases W) (i : Fin W.model.leaves.length) :
    RayRelation A.steps.delta (A.steps.pathSign (W.path i) (W.path i).length)
      (A.phase (leafAt W.model i).group + (A.offset i : ℝ))
      (A.phase (leafAt W.model (W.pairing.mate i)).group +
        (A.offset (W.pairing.mate i) : ℝ) + (endpointShift W.pairing i : ℝ)) := by
  let b : Bool := if W.encodeFlip i then !false else false
  have hp := A.steps.path_relation (W.path i) b (W.path i).length le_rfl
  rw [W.pathStart, W.pathFinish] at hp
  have hslots := W.pathSlots i false
  change (W.path i).bit (W.path i).length b = _ at hslots
  rw [hslots] at hp
  have hstart := A.leaf i false
  have hfinish := A.leaf (W.pairing.mate i)
    (if W.pairing.reverseEnds i then !false else false)
  have hr := (hstart.trans hp).trans hfinish.symm_one
  cases hz : W.pairing.reverseEnds i <;>
    simpa [endpointShift, hz] using hr

noncomputable def ActualLeafPhases.equations {D : Three} {models : List Model}
    {W : FiniteWitness D models} (A : ActualLeafPhases W) :
    PhaseEquations W.pairing where
  phase := A.phase
  offset := A.offset
  delta := A.steps.delta
  eta i := A.steps.pathSign (W.path i) (W.path i).length
  n i := Classical.choose (A.relation i)
  k i := Classical.choose (Classical.choose_spec (A.relation i))
  signs i := A.steps.pathSign_unit (W.path i) (W.path i).length
  equation i := Classical.choose_spec (Classical.choose_spec (A.relation i))
  halfOffset := A.halfOffset
  reverseSame := A.reverseSame
  forwardSame := A.forwardSame

theorem ActualLeafPhases.rational {D : Three} {models : List Model}
    {W : FiniteWitness D models} (A : ActualLeafPhases W) (hE : Events W.pairing) :
    RationalPhase A.steps.delta ∧
      ∀ a : ℕ, a < W.model.groups → RationalPhase (A.phase a) :=
  A.equations.rational W.admissible.1 hE


/-- The chart parameters of R3 §7, after ordering the two motions of equal
handedness first. All angles are in units of π. -/
structure ChartParameters where
  epsilon : ℤ
  epsilonUnit : epsilon = 1 ∨ epsilon = -1
  alpha0 : ℝ
  alpha1 : ℝ
  alpha2 : ℝ

def ChartParameters.t (C : ChartParameters) : ℝ :=
  (C.epsilon * C.alpha0 - C.epsilon * C.alpha2) / 2

def ChartParameters.s (C : ChartParameters) : ℝ := C.t - C.epsilon * C.alpha0

def ChartParameters.delta (C : ChartParameters) : ℝ :=
  C.epsilon * (C.alpha1 - C.alpha0)

theorem ChartParameters.action0 (C : ChartParameters) (x y : ℝ) (k : ℤ)
    (h : y = C.alpha0 + (C.epsilon : ℝ) * x + 2 * (k : ℝ)) :
    RayRelation C.delta 1 (x + C.t) ((C.epsilon : ℝ) * y + C.s) := by
  refine ⟨0,C.epsilon * k,?_⟩
  rw [h]
  push_cast
  rcases C.epsilonUnit with he | he
  · simp [ChartParameters.s, he]; ring
  · simp [ChartParameters.s, he]; ring

theorem ChartParameters.action1 (C : ChartParameters) (x y : ℝ) (k : ℤ)
    (h : y = C.alpha1 + (C.epsilon : ℝ) * x + 2 * (k : ℝ)) :
    RayRelation C.delta 1 (x + C.t) ((C.epsilon : ℝ) * y + C.s) := by
  refine ⟨1,C.epsilon * k,?_⟩
  rw [h]
  push_cast
  rcases C.epsilonUnit with he | he
  · simp [ChartParameters.s, ChartParameters.delta, he]; ring
  · simp [ChartParameters.s, ChartParameters.delta, he]; ring

theorem ChartParameters.action2 (C : ChartParameters) (x y : ℝ) (k : ℤ)
    (h : y = C.alpha2 - (C.epsilon : ℝ) * x + 2 * (k : ℝ)) :
    RayRelation C.delta (-1) (x + C.t) ((C.epsilon : ℝ) * y + C.s) := by
  refine ⟨0,C.epsilon * k,?_⟩
  rw [h]
  push_cast
  rcases C.epsilonUnit with he | he
  · simp [ChartParameters.s, ChartParameters.t, he]; ring
  · simp [ChartParameters.s, ChartParameters.t, he]; ring

theorem RayRelation.symm_unit {delta : ℝ} {eta : ℤ} {x y : ℝ}
    (h : RayRelation delta eta x y) (he : eta = 1 ∨ eta = -1) :
    RayRelation delta eta y x := by
  rcases he with rfl | rfl
  · exact h.symm_one
  · obtain ⟨n,k,h⟩ := h
    refine ⟨n,k,?_⟩
    push_cast at h ⊢
    linarith

theorem ChartParameters.rational_angles (C : ChartParameters)
    (ht : RationalPhase C.t) (hs : RationalPhase C.s) (hd : RationalPhase C.delta) :
    RationalPhase C.alpha0 ∧ RationalPhase C.alpha1 ∧ RationalPhase C.alpha2 := by
  obtain ⟨t,ht⟩ := ht
  obtain ⟨s,hs⟩ := hs
  obtain ⟨d,hd⟩ := hd
  refine ⟨⟨(C.epsilon : ℚ) * (t-s), ?_⟩,
    ⟨(C.epsilon : ℚ) * (t-s+d), ?_⟩,
    ⟨(C.epsilon : ℚ) * (-t-s), ?_⟩⟩
  · push_cast
    rw [← ht, ← hs]
    rcases C.epsilonUnit with he | he
    · simp [ChartParameters.s, he]; ring
    · simp [ChartParameters.s, he]; ring
  · push_cast
    rw [← ht, ← hs, ← hd]
    rcases C.epsilonUnit with he | he
    · simp [ChartParameters.s, ChartParameters.delta, he]; ring
    · simp [ChartParameters.s, ChartParameters.delta, he]; ring
  · push_cast
    rw [← ht, ← hs]
    rcases C.epsilonUnit with he | he
    · simp [ChartParameters.s, ChartParameters.t, he]; ring
    · simp [ChartParameters.s, ChartParameters.t, he]; ring

end CurvedDudeney.Zeta
