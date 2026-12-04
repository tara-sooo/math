import CurvedDudeney.Epsilon.CertifiedHints

set_option autoImplicit false
namespace CurvedDudeney.Epsilon

/-- All possible signed row columns allowed by an endpoint test, ignoring
the involution constraint. Every actual admissible pairing has a subset of
this support. Only a negative-demand dual is used at this stage. -/
def possibleColumns (M : Model) (wf : M.WellFormed)
    (allowed : Fin M.leaves.length → Fin M.leaves.length → Bool → Bool) :
    List (ColumnType M) :=
  (List.finRange M.leaves.length).flatMap fun i =>
    (List.finRange M.leaves.length).filterMap fun j =>
      if i != j && (allowed i j false || allowed i j true) then
        some (pairColumn M wf (i,j,false)) else none

theorem column_mem_possible (M : Model) (P : Pairing M) (wf : M.WellFormed)
    (allowed : Fin M.leaves.length → Fin M.leaves.length → Bool → Bool)
    (ha : ∀ i, allowed i (P.mate i) (P.reverseEnds i) = true)
    (c : ColumnType M) (hc : c ∈ columnSupport M P wf) :
    c ∈ possibleColumns M wf allowed := by
  obtain ⟨i,hi⟩ := List.mem_ofFn.mp hc
  have hb : (allowed i (P.mate i) false || allowed i (P.mate i) true) = true := by
    have h := ha i
    cases he : P.reverseEnds i with
    | false =>
      rw [he] at h
      simp only [h,Bool.true_or]
    | true =>
      rw [he] at h
      simp only [h,Bool.or_true]
  have hn : (i != P.mate i) = true := by
    simpa using (P.noFixed i).symm
  have hcol : pairColumn M wf (i,P.mate i,false) = c :=
    (pairColumn_eq M P wf (i,P.mate i,false) rfl).trans hi
  unfold possibleColumns
  apply List.mem_flatMap.mpr
  refine ⟨i,by simp,?_⟩
  apply List.mem_filterMap.mpr
  refine ⟨P.mate i,by simp,?_⟩
  simp only [hn,hb,Bool.and_self,if_true,Option.some.injEq]
  exact hcol

theorem supportKey_subset_bit (M : Model) (S T : List (ColumnType M))
    (h : ∀ c ∈ S, c ∈ T) (k : ℕ)
    (hk : (supportKey M S).testBit k = true) :
    (supportKey M T).testBit k = true := by
  obtain ⟨c,hc,hk'⟩ := (supportKey_bit M S k).mp hk
  exact (supportKey_bit M T k).mpr ⟨c,h c hc,hk'⟩

theorem supportKey_disjoint_mono (M : Model) (S T : List (ColumnType M))
    (h : ∀ c ∈ S, c ∈ T) (bad : ℕ)
    (hb : supportKey M T &&& bad = 0) : supportKey M S &&& bad = 0 := by
  apply Nat.eq_of_testBit_eq
  intro k
  rw [Nat.testBit_and,Nat.zero_testBit]
  cases hk : (supportKey M S).testBit k with
  | false => rfl
  | true =>
    have ht := supportKey_subset_bit M S T h k hk
    have hz := no_intersection_bit _ _ _ hb ht
    rw [hz]
    rfl

def negativeHint (key : ℕ) (h : DualHint) : Bool :=
  h.2.2.1 && (key &&& h.1 == 0)

def coverDualReject (M : Model) (wf : M.WellFormed)
    (allowed : Fin M.leaves.length → Fin M.leaves.length → Bool → Bool) : Bool :=
  let key := supportKey M (possibleColumns M wf allowed)
  (certifiedHints M.rows).any (negativeHint key)

theorem coverDualReject_sound (M : Model) (P : Pairing M) (wf : M.WellFormed)
    (allowed : Fin M.leaves.length → Fin M.leaves.length → Bool → Bool)
    (ha : ∀ i, allowed i (P.mate i) (P.reverseEnds i) = true)
    (h : coverDualReject M wf allowed = true) : ¬ PositiveMetric P := by
  obtain ⟨hint,hh,hk⟩ := List.any_eq_true.mp h
  simp only [negativeHint,Bool.and_eq_true,beq_iff_eq] at hk
  have hc := List.all_eq_true.mp (certifiedHints_valid M.rows) hint hh
  rw [← hintCheck_sameRows M hint] at hc
  have hz := supportKey_disjoint_mono M (columnSupport M P wf)
    (possibleColumns M wf allowed) (column_mem_possible M P wf allowed ha) hint.1 hk.2
  have hmay : hintMayWork (supportKey M (columnSupport M P wf)) hint = true := by
    simp only [hintMayWork,hz,beq_self_eq_true,hk.1,Bool.true_or,Bool.and_self]
  have hs (c : ColumnType M) (hm : c ∈ columnSupport M P wf) :
      (c.1.2 = -1 ∨ c.1.2 = 1) ∧ (c.2.2 = -1 ∨ c.2.2 = 1) := by
    obtain ⟨i,hi⟩ := List.mem_ofFn.mp hm
    rw [← hi]
    simp only [columnType]
    constructor <;> unfold Leaf.sign <;> split <;> simp
  exact checkDual_sound M P wf (rawY M hint.2.2.2)
    (hint_mask_sound M (columnSupport M P wf) hint hs hc hmay)

#print axioms coverDualReject_sound

end CurvedDudeney.Epsilon
