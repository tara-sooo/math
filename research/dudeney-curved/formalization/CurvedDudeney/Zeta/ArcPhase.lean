import CurvedDudeney.Zeta.RoundTwoImpl
import CurvedDudeney.ArcGeometry
import CurvedDudeney.ArcProjection

set_option autoImplicit false
noncomputable section
namespace CurvedDudeney.Zeta.ArcPhase
open CurvedDudeney.Zeta

/- The witness-dependent specialization of the verified R2 chart
arguments. Generic chord transport, affine motion, rational phase and
finite generator lemmas are reused from Zeta, without constructing a
legacy RetainedProvenance or a virtual finite witness. -/

theorem leaf_group_source {D : Three} {I : Incidence D} {F : Skeleton I}
    (W : CertifiedFiniteWitnessArcs F) (i : Fin W.witness.model.leaves.length)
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
    (W : CertifiedFiniteWitnessArcs F) (i : Fin W.witness.model.leaves.length)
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
    (W : CertifiedFiniteWitnessArcs F) (i j : Fin W.witness.model.leaves.length)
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


theorem same_group_path_mod_four {D : Three} {I : Incidence D} {F : Skeleton I}
    (W : CertifiedFiniteWitnessArcs F) (i : Fin W.witness.model.leaves.length)
    (h : (leafAt W.witness.model i).group =
      (leafAt W.witness.model (W.witness.pairing.mate i)).group) :
    (W.witness.path i).length % 4 = 3 := by
  apply samePlacement_length_mod_four
  rw [W.witness.pathStart, W.witness.pathFinish]
  exact (same_group_placement W i _ h).symm


structure OrientedIncidence {D : Three} {I : Incidence D} {F : Skeleton I}
    (W : CertifiedFiniteWitnessArcs F) : Prop where
  motion : ∀ i, motionHand (D.motion i) =
    if W.provenance.forward .source i = W.provenance.forward .target i then 1 else -1
  twin : ∀ e, W.witness.overlap.twin e ≠ e →
    W.witness.overlap.flip e =
      (W.provenance.forward e.1 (W.witness.diagram.owner e.2) ==
       W.provenance.forward e.1 (W.witness.diagram.owner (W.witness.overlap.twin e).2))
  leaf : ∀ i, W.witness.encodeFlip i =
    !W.provenance.forward (W.witness.edgeOf i).1
      (W.witness.diagram.owner (W.witness.edgeOf i).2)

private theorem chartWeight_congruent {D : Three} {I : Incidence D} {F : Skeleton I}
    {W : CertifiedFiniteWitnessArcs F} (H : OrientedIncidence W)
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
    {W : CertifiedFiniteWitnessArcs F} (H : OrientedIncidence W)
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
    {W : CertifiedFiniteWitnessArcs F} (H : OrientedIncidence W)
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
    {W : CertifiedFiniteWitnessArcs F} (H : OrientedIncidence W)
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
    {W : CertifiedFiniteWitnessArcs F} (H : OrientedIncidence W)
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
    {W : CertifiedFiniteWitnessArcs F} (H : OrientedIncidence W)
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


private theorem opposite_hand {f g : Plane ≃ᵢ Plane}
    (h : motionHand f ≠ motionHand g) : motionHand g = -motionHand f := by
  rcases motionHand_unit f with hf | hf <;> rcases motionHand_unit g with hg | hg <;> omega

theorem mixedMotions_of_anchor {D : Three} {I : Incidence D} {F : Skeleton I}
    {W : CertifiedFiniteWitnessArcs F} (H : OrientedIncidence W) (ha : Anchor W.witness.pairing) :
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

structure ChartLeafData {D : Three} {I : Incidence D} {F : Skeleton I}
    (W : CertifiedFiniteWitnessArcs F) (M : MixedMotions D) where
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
    {W : CertifiedFiniteWitnessArcs F} {M : MixedMotions D}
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
    {W : CertifiedFiniteWitnessArcs F} {M : MixedMotions D} (L : ChartLeafData W M)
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
    {W : CertifiedFiniteWitnessArcs F} {M : MixedMotions D} (L : ChartLeafData W M)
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


def leafRay {D : Three} {I : Incidence D} {F : Skeleton I}
    (W : CertifiedFiniteWitnessArcs F) (i : Fin W.witness.model.leaves.length) : Plane :=
  slotRay (W.witness.edgeOf i) (W.witness.encodeFlip i)

theorem leafRay_nonzero {D : Three} {I : Incidence D} {F : Skeleton I}
    (W : CertifiedFiniteWitnessArcs F) (i : Fin W.witness.model.leaves.length) :
    leafRay W i ≠ 0 := slotRay_nonzero _ _

theorem exterior_leaf_phase {D : Three} {I : Incidence D} {F : Skeleton I}
    (W : CertifiedFiniteWitnessArcs F) (i : Fin W.witness.model.leaves.length)
    (hr : (leafAt W.witness.model i).row < 7) :
    RationalPhase (physicalPhase (leafRay W i)) :=
  exterior_phase (W.exteriorRow i hr (W.witness.encodeFlip i))
    (W.exteriorRow i hr (!W.witness.encodeFlip i)) (leafRay_nonzero W i)

theorem internal_leaf_parallel {D : Three} {I : Incidence D} {F : Skeleton I}
    (W : CertifiedFiniteWitnessArcs F) (i j : Fin W.witness.model.leaves.length)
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
    (W : CertifiedFiniteWitnessArcs F) (M : MixedMotions D)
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
    (W : CertifiedFiniteWitnessArcs F) : Prop :=
  ∀ i j : Fin W.witness.model.leaves.length,
    (leafAt W.witness.model i).group = 0 →
    (leafAt W.witness.model j).group = 0 →
    (leafAt W.witness.model i).row = (leafAt W.witness.model j).row →
    ∃ t : ℝ, 0 < t ∧ leafRay W j = t • leafRay W i


/-- Canonical base phases: the horizontal exterior chart shifts, and one
actual encoded leaf for each nonempty internal direction group. -/
def groupPhase {D : Three} {I : Incidence D} {F : Skeleton I}
    (W : CertifiedFiniteWitnessArcs F) (M : MixedMotions D) (a : ℕ) : ℝ := by
  classical
  exact if a = 0 then M.chart.t else if a = 1 then M.chart.s else
    if h : ∃ i : Fin W.witness.model.leaves.length,
        (leafAt W.witness.model i).group = a then
      M.chartRay (W.witness.edgeOf (Classical.choose h)) (W.witness.encodeFlip (Classical.choose h))
    else 0

theorem groupOffset_exists {D : Three} {I : Incidence D} {F : Skeleton I}
    (W : CertifiedFiniteWitnessArcs F) (M : MixedMotions D)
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
    (W : CertifiedFiniteWitnessArcs F) (M : MixedMotions D)
    (i : Fin W.witness.model.leaves.length) : ℚ :=
  Classical.choose (groupOffset_exists W M i)

theorem groupOffset_eq {D : Three} {I : Incidence D} {F : Skeleton I}
    (W : CertifiedFiniteWitnessArcs F) (M : MixedMotions D)
    (i : Fin W.witness.model.leaves.length) :
    M.chartRay (W.witness.edgeOf i) (W.witness.encodeFlip i) =
      groupPhase W M (leafAt W.witness.model i).group + (groupOffset W M i : ℝ) :=
  Classical.choose_spec (groupOffset_exists W M i)

theorem groupOffset_half {D : Three} {I : Incidence D} {F : Skeleton I}
    {W : CertifiedFiniteWitnessArcs F} (M : MixedMotions D) (H : ExteriorAligned W)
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
    (W : CertifiedFiniteWitnessArcs F) (M : MixedMotions D)
    (H : ExteriorAligned W) : ChartLeafData W M where
  phase := groupPhase W M
  offset := groupOffset W M
  start i := ⟨0,by simpa using groupOffset_eq W M i⟩
  halfOffset i hi hj hr := groupOffset_half M H i _ hi hj hr
  sourceBase := ⟨0,by simp [groupPhase]⟩
  targetBase := ⟨0,by simp [groupPhase]⟩

/-- The actual pass carrier is already one retained selected arc ID. -/
theorem passCarrier_retainedEdge {D : Three} {I : Incidence D} {F : Skeleton I}
    (W : CertifiedFiniteWitnessArcs F) (c : Placement) (v w : Plane)
    (h : (v,w) ∈ W.witness.diagram.passCarrier c) :
    ∃ e : Fin W.witness.diagram.edgeCount,
      W.boundary.selected (W.provenance.arcID e) = true ∧
      v = W.witness.diagram.placedVertex c e false ∧
      w = W.witness.diagram.placedVertex c e true := by
  obtain ⟨e,he,hv,hw,_⟩ := (W.provenance.passCarrierExact c v w).mp h
  exact ⟨e,he,hv,hw⟩

def PassPathReachability {D : Three} {I : Incidence D} {F : Skeleton I}
    (W : CertifiedFiniteWitnessArcs F) : Prop :=
  ∀ c (e : Fin W.witness.diagram.edgeCount),
    (W.witness.diagram.placedVertex c e false,
      W.witness.diagram.placedVertex c e true) ∈ W.witness.diagram.passCarrier c →
    ∃ (i : Fin W.witness.model.leaves.length) (j : ℕ),
      j ≤ (W.witness.path i).length ∧ (W.witness.path i).edge j = (c,e)

theorem ChartLeafData.control_of_passPaths {D : Three} {I : Incidence D} {F : Skeleton I}
    {W : CertifiedFiniteWitnessArcs F} {M : MixedMotions D} (L : ChartLeafData W M)
    (hd : RationalPhase M.chart.delta)
    (hg : ∀ a : ℕ, a < W.witness.model.groups → RationalPhase (L.phase a))
    (reach : PassPathReachability W) : DirectionControl realCyclotomic W.witness.diagram := by
  have hm := L.motion_rational hd hg
  constructor
  · intro i v hv j
    exact motion_mem_of_rational (D.motion i) (hm i) v hv j
  · rintro c ⟨v,w⟩ hp
    obtain ⟨e,_,hv,hw⟩ := passCarrier_retainedEdge W c v w hp
    obtain ⟨i,j,hj,he⟩ := reach c e (by rw [← hv,← hw]; exact hp)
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

/-- Positive order and exterior alignment are actual geometric data,
not an assertion of rationality or realization of arbitrary labels. -/
def PhaseGeometryProvider : Prop :=
  ∀ (D : Three) (I : Incidence D), IncidenceGeometry I →
    ∀ (F : Skeleton I), Beta.SkeletonCertificate F → FiniteResidual F →
      ∀ W : CertifiedFiniteWitnessArcs F, OrientedIncidence W ∧ ExteriorAligned W

def PassPathProvider : Prop :=
  ∀ (D : Three) (I : Incidence D), IncidenceGeometry I →
    ∀ (F : Skeleton I), Beta.SkeletonCertificate F → FiniteResidual F →
      ∀ W : CertifiedFiniteWitnessArcs F, PassPathReachability W

structure PhysicalArcPhaseCertificate {D : Three} {I : Incidence D} {F : Skeleton I}
    (W : CertifiedFiniteWitnessArcs F) where
  orientation : OrientedIncidence W
  mixed : MixedMotions D
  labels : ChartLeafData W mixed
  passPaths : PassPathReachability W

def CertifiedPhysicalArcPhase : Prop :=
  ∀ (D : Three) (I : Incidence D), IncidenceGeometry I →
    ∀ (F : Skeleton I), Beta.SkeletonCertificate F → FiniteResidual F →
      ∀ W : CertifiedFiniteWitnessArcs F, Events W.witness.pairing →
        Nonempty (PhysicalArcPhaseCertificate W)

theorem physicalArcPhase_of_geometry (H : PhaseGeometryProvider) (R : PassPathProvider) :
    CertifiedPhysicalArcPhase := by
  intro D I J F S hF W hE
  obtain ⟨O,E⟩ := H D I J F S hF W
  obtain ⟨M⟩ := mixedMotions_of_anchor O hE.2.1
  exact ⟨⟨O,M,chartLeafData W M E,R D I J F S hF W⟩⟩

theorem PhysicalArcPhaseCertificate.direction {D : Three} {I : Incidence D}
    {F : Skeleton I} {W : CertifiedFiniteWitnessArcs F}
    (A : PhysicalArcPhaseCertificate W) (hE : Events W.witness.pairing) :
    DirectionControl realCyclotomic W.witness.diagram := by
  obtain ⟨hd,hg⟩ := (A.labels.toActual A.orientation).rational hE
  exact A.labels.control_of_passPaths hd hg A.passPaths

end CurvedDudeney.Zeta.ArcPhase

namespace CurvedDudeney

def CertifiedEventContradictionArcs : Prop :=
  ∀ (D : Three) (I : Incidence D), IncidenceGeometry I →
    ∀ (F : Skeleton I), Beta.SkeletonCertificate F → FiniteResidual F →
      ∀ W : CertifiedFiniteWitnessArcs F, Events W.witness.pairing → False

theorem certifiedEventArcs_of_physical (phase : Zeta.ArcPhase.CertifiedPhysicalArcPhase) :
    CertifiedEventContradictionArcs := by
  intro D I J F S hF W hE
  obtain ⟨A⟩ := phase D I J F S hF W hE
  exact Zeta.projection_contradiction_arcs W.atoms (A.direction hE) Zeta.realCyclotomic_obstruction

theorem certifiedEventArcs_of_geometry (H : Zeta.ArcPhase.PhaseGeometryProvider)
    (R : Zeta.ArcPhase.PassPathProvider) : CertifiedEventContradictionArcs :=
  certifiedEventArcs_of_physical (Zeta.ArcPhase.physicalArcPhase_of_geometry H R)

end CurvedDudeney
