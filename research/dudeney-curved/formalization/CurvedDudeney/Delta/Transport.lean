import CurvedDudeney.Contracts

set_option autoImplicit false
noncomputable section
namespace CurvedDudeney.Delta

/-- Length of a retained occurrence, independent of its slot encoding. -/
def occurrenceLength {D : Three} {G : RetainedDiagram D}
    (e : Occurrence G) : ℝ :=
  dist (G.placedVertex e.1 e.2 false) (G.placedVertex e.1 e.2 true)

theorem congruent_length {D : Three} {G : RetainedDiagram D}
    (e : Occurrence G) : occurrenceLength (congruent e) = occurrenceLength e := by
  rcases e with ⟨c, i⟩
  cases c with
  | source =>
    change dist (G.placedVertex .target i false) (G.placedVertex .target i true) =
      dist (G.placedVertex .source i false) (G.placedVertex .source i true)
    rw [(G.coordinates i false).2, (G.coordinates i true).2,
      (G.coordinates i false).1, (G.coordinates i true).1]
    exact (D.motion (G.owner i)).isometry.dist_eq _ _
  | target =>
    change dist (G.placedVertex .source i false) (G.placedVertex .source i true) =
      dist (G.placedVertex .target i false) (G.placedVertex .target i true)
    rw [(G.coordinates i false).1, (G.coordinates i true).1,
      (G.coordinates i false).2, (G.coordinates i true).2]
    exact ((D.motion (G.owner i)).isometry.dist_eq _ _).symm

theorem overlap_length {D : Three} {G : RetainedDiagram D}
    (O : Overlap G) (e : Occurrence G) :
    occurrenceLength (O.twin e) = occurrenceLength e := by
  by_cases h : O.twin e = e
  · rw [h]
  · have h0 := O.coords e false h
    have h1 := O.coords e true h
    unfold occurrenceLength
    cases hb : O.flip e with
    | false =>
      simp [hb] at h0 h1
      rw [h0, h1]
    | true =>
      simp [hb] at h0 h1
      rw [h0, h1, dist_comm]

theorem path_length_at {D : Three} {G : RetainedDiagram D}
    {O : Overlap G} (p : EdgePath O) (n : ℕ) (hn : n ≤ p.length) :
    occurrenceLength (p.edge n) = occurrenceLength (p.edge 0) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [p.step n (by omega)]
    split
    · exact (congruent_length _).trans (ih (by omega))
    · exact (overlap_length O _).trans (ih (by omega))

theorem paired_length_from_path {D : Three} {models : List Model}
    (W : FiniteWitness D models) (i : Fin W.model.leaves.length) :
    occurrenceLength (W.edgeOf i) =
      occurrenceLength (W.edgeOf (W.pairing.mate i)) := by
  have h := path_length_at (W.path i) (W.path i).length (le_refl _)
  rw [W.pathStart i, W.pathFinish i] at h
  exact h.symm

/-- Actual leaves are fixed occurrences of the diagram's overlap map. No
coordinate quotient is used, including at coincident artificial sites. -/
def ActualLeaf {D : Three} {models : List Model} (W : FiniteWitness D models) :=
  {e : Occurrence W.diagram // W.overlap.twin e = e}

/-- The indexing is a bijection onto exactly the fixed occurrences. -/
def leafEquiv {D : Three} {models : List Model} (W : FiniteWitness D models) :
    Fin W.model.leaves.length ≃ ActualLeaf W :=
  Equiv.ofBijective
    (fun i => ⟨W.edgeOf i, (W.allLeaves _).2 ⟨i, rfl⟩⟩) (by
      constructor
      · intro i j h
        exact W.edgeOfInjective (congrArg Subtype.val h)
      · intro e
        obtain ⟨i, hi⟩ := (W.allLeaves e.val).1 e.property
        exact ⟨i, Subtype.ext hi⟩)

variable {D : Three} {models : List Model} (W : FiniteWitness D models)

def actualMate (e : ActualLeaf W) : ActualLeaf W :=
  leafEquiv W (W.pairing.mate ((leafEquiv W).symm e))

def actualGroup (e : ActualLeaf W) : ℕ :=
  (leafAt W.model ((leafEquiv W).symm e)).group

def actualRow (e : ActualLeaf W) : ℕ :=
  (leafAt W.model ((leafEquiv W).symm e)).row

def actualReverse (e : ActualLeaf W) : Bool :=
  W.pairing.reverseEnds ((leafEquiv W).symm e)

def actualPath (e : ActualLeaf W) : EdgePath W.overlap :=
  W.path ((leafEquiv W).symm e)

theorem actualMate_involutive (e : ActualLeaf W) :
    actualMate W (actualMate W e) = e := by
  simp [actualMate, W.pairing.involution]

theorem actualMate_ne (e : ActualLeaf W) : actualMate W e ≠ e := by
  intro h
  have h' := congrArg (leafEquiv W).symm h
  exact W.pairing.noFixed _ (by simpa [actualMate] using h')

theorem actualPath_start (e : ActualLeaf W) :
    (actualPath W e).edge 0 = e.val := by
  change (W.path ((leafEquiv W).symm e)).edge 0 = e.val
  rw [W.pathStart]
  have h := congrArg Subtype.val ((leafEquiv W).apply_symm_apply e)
  exact h

theorem actualPath_finish (e : ActualLeaf W) :
    (actualPath W e).edge (actualPath W e).length = (actualMate W e).val := by
  change (W.path ((leafEquiv W).symm e)).edge
    (W.path ((leafEquiv W).symm e)).length = (actualMate W e).val
  rw [W.pathFinish]
  rfl

/-- The physical tag, not the point coordinate. The bit is the model bit,
translated to the intrinsic orientation at this very occurrence. -/
def actualSite (e : ActualLeaf W) (b : Bool) :
    Σ c : Placement, Fin (W.diagram.siteCount c) :=
  ⟨e.val.1, W.diagram.site e.val.1 e.val.2
    (if W.encodeFlip ((leafEquiv W).symm e) then !b else b)⟩

def actualSlotBit (e : ActualLeaf W) (b : Bool) : Bool :=
  if W.encodeFlip ((leafEquiv W).symm e) then !b else b

theorem actualPath_slots (e : ActualLeaf W) (b : Bool) :
    (actualPath W e).bit (actualPath W e).length (actualSlotBit W e b) =
      actualSlotBit W (actualMate W e) (if actualReverse W e then !b else b) := by
  unfold actualPath actualSlotBit actualMate actualReverse
  rw [Equiv.symm_apply_apply]
  have h := W.pathSlots ((leafEquiv W).symm e) b
  cases h₁ : W.encodeFlip ((leafEquiv W).symm e) <;>
    cases h₂ : W.encodeFlip (W.pairing.mate ((leafEquiv W).symm e)) <;>
    cases h₃ : W.pairing.reverseEnds ((leafEquiv W).symm e) <;>
    cases b <;> simp_all

def ActualHalf : Prop :=
  ∃ e : ActualLeaf W, actualGroup W e = 0 ∧
    actualGroup W (actualMate W e) = 0 ∧
    actualRow W e = actualRow W (actualMate W e) ∧ actualReverse W e = true

def ActualAnchor : Prop :=
  ∃ e : ActualLeaf W, actualGroup W e < 2 ∧
    actualGroup W e = actualGroup W (actualMate W e) ∧ actualReverse W e = false

def ActualGroupEdge (a b : ℕ) : Prop :=
  ∃ e : ActualLeaf W, actualGroup W e = a ∧ actualGroup W (actualMate W e) = b

def ActualConnected : Prop :=
  ∀ a b : ℕ, a < W.model.groups → b < W.model.groups →
    Relation.ReflTransGen (ActualGroupEdge W) a b

theorem half_iff : Half W.pairing ↔ ActualHalf W := by
  constructor
  · rintro ⟨i, hi⟩
    exact ⟨leafEquiv W i, by simpa only [actualGroup, actualRow, actualMate,
      actualReverse, Equiv.symm_apply_apply] using hi⟩
  · rintro ⟨e, he⟩
    exact ⟨(leafEquiv W).symm e, by simpa only [actualGroup, actualRow,
      actualMate, actualReverse, Equiv.symm_apply_apply] using he⟩

theorem anchor_iff : Anchor W.pairing ↔ ActualAnchor W := by
  constructor
  · rintro ⟨i, hi⟩
    exact ⟨leafEquiv W i, by simpa only [actualGroup, actualMate,
      actualReverse, Equiv.symm_apply_apply] using hi⟩
  · rintro ⟨e, he⟩
    exact ⟨(leafEquiv W).symm e, by simpa only [actualGroup, actualMate,
      actualReverse, Equiv.symm_apply_apply] using he⟩

theorem groupEdge_iff (a b : ℕ) :
    GroupEdge W.pairing a b ↔ ActualGroupEdge W a b := by
  constructor
  · rintro ⟨i, hi⟩
    exact ⟨leafEquiv W i, by simpa only [actualGroup, actualMate,
      Equiv.symm_apply_apply] using hi⟩
  · rintro ⟨e, he⟩
    exact ⟨(leafEquiv W).symm e, by simpa only [actualGroup, actualMate,
      Equiv.symm_apply_apply] using he⟩

theorem connected_iff : ConnectedGroups W.pairing ↔ ActualConnected W := by
  have h : GroupEdge W.pairing = ActualGroupEdge W := by
    funext a b
    exact propext (groupEdge_iff W a b)
  unfold ConnectedGroups ActualConnected
  rw [h]

theorem events_iff : Events W.pairing ↔
    ActualHalf W ∧ ActualAnchor W ∧ ActualConnected W := by
  exact and_congr (half_iff W) (and_congr (anchor_iff W) (connected_iff W))

end CurvedDudeney.Delta
