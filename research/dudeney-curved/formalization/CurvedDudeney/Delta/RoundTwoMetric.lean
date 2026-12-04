import CurvedDudeney.FiniteGeometry
import CurvedDudeney.Delta.Transport

set_option autoImplicit false
noncomputable section
namespace CurvedDudeney.Delta
open scoped BigOperators

/-- The actual nonzero retained endpoints imply positive Euclidean length
even for a virtual edge, without assuming an embedded polygon. -/
theorem occurrenceLength_pos {D : Three} {G : RetainedDiagram D}
    (e : Occurrence G) : 0 < occurrenceLength e := by
  rcases e with ⟨c,i⟩
  unfold occurrenceLength
  apply dist_pos.mpr
  cases c with
  | source =>
    rw [(G.coordinates i false).1, (G.coordinates i true).1]
    exact G.nonzero i
  | target =>
    rw [(G.coordinates i false).2, (G.coordinates i true).2]
    exact fun h => G.nonzero i ((D.motion (G.owner i)).injective h)

/-- The leaf-mate sum is exactly the sum of single signed incidences,
with one representative per pair. -/
theorem sum_pairs_once {M : Model} (P : Pairing M)
    (f : Fin M.leaves.length → ℝ) :
    (∑ i : Fin M.leaves.length,
      if i.val < (P.mate i).val then f i + f (P.mate i) else 0) = ∑ i, f i := by
  classical
  let g := fun i : Fin M.leaves.length => if i.val < (P.mate i).val then f i else 0
  let h := fun i : Fin M.leaves.length => if (P.mate i).val < i.val then f i else 0
  let E : Fin M.leaves.length ≃ Fin M.leaves.length :=
    ⟨P.mate, P.mate, P.involution, P.involution⟩
  have reindex : (∑ i, h (P.mate i)) = ∑ i, h i := by
    exact E.sum_comp h
  have hp (i : Fin M.leaves.length) : i.val ≠ (P.mate i).val := by
    intro he
    exact P.noFixed i (Fin.ext he).symm
  have hsplit (i : Fin M.leaves.length) :
      (if i.val < (P.mate i).val then f i + f (P.mate i) else 0) =
        g i + h (P.mate i) := by
    dsimp [g,h]
    rw [P.involution]
    split_ifs <;> simp
  have hfull (i : Fin M.leaves.length) : g i + h i = f i := by
    change (if i.val < (P.mate i).val then f i else 0) +
      (if (P.mate i).val < i.val then f i else 0) = f i
    rcases lt_or_gt_of_ne (hp i) with hi | hi
    · rw [if_pos hi, if_neg (not_lt_of_ge hi.le), add_zero]
    · rw [if_neg (not_lt_of_ge hi.le), if_pos hi, zero_add]
  calc
    _ = ∑ i, (g i + h (P.mate i)) := Finset.sum_congr rfl fun i _ => hsplit i
    _ = (∑ i, g i) + ∑ i, h (P.mate i) := Finset.sum_add_distrib
    _ = (∑ i, g i) + ∑ i, h i := by rw [reindex]
    _ = ∑ i, (g i + h i) := Finset.sum_add_distrib.symm
    _ = _ := Finset.sum_congr rfl fun i _ => hfull i

/-- A genuine row-sum identity on individual leaf lengths implies the
common paired metric; no separate positive length assignment is chosen. -/
theorem positiveMetricWith_of_rows {M : Model} (P : Pairing M)
    (L : Fin M.leaves.length → ℝ) (pos : ∀ i, 0 < L i)
    (mateLength : ∀ i, L (P.mate i) = L i)
    (rows : ∀ r : ℕ, r < M.rows →
      (∑ i : Fin M.leaves.length,
        L i * (if (leafAt M i).row = r then ((leafAt M i).sign : ℝ) else 0)) =
          demand r) : PositiveMetricWith P L := by
  refine ⟨pos, mateLength, ?_⟩
  intro r hr
  let f := fun i : Fin M.leaves.length =>
    L i * (if (leafAt M i).row = r then ((leafAt M i).sign : ℝ) else 0)
  calc
    _ = (∑ i : Fin M.leaves.length,
        if i.val < (P.mate i).val then f i + f (P.mate i) else 0) := by
      apply Finset.sum_congr rfl
      intro i _
      dsimp [f]
      rw [mateLength, mul_add]
    _ = ∑ i, f i := sum_pairs_once P f
    _ = demand r := rows r hr

variable {D : Three} {G : RetainedDiagram D} {M : Model}
  (O : Overlap G) (e : Fin M.leaves.length ≃ FixedOf O.twin)
  (flip : Fin M.leaves.length → Bool)

def actualNormalizedLength (i : Fin M.leaves.length) : ℝ :=
  occurrenceLength (e i).val / equalAreaSide

theorem actual_length_pair (i : Fin M.leaves.length) :
    occurrenceLength (e ((pairingFromDiagram O e flip).mate i)).val =
      occurrenceLength (e i).val := by
  have h := path_length_at (occurrencePath O (e i))
    (occurrencePath O (e i)).length (le_refl _)
  rw [pairingFromDiagram_pathFinish O e flip i, occurrencePath_start] at h
  exact h

theorem actualMetric_from_rows
    (rows : ∀ r : ℕ, r < M.rows →
      (∑ i : Fin M.leaves.length, actualNormalizedLength O e i *
        (if (leafAt M i).row = r then ((leafAt M i).sign : ℝ) else 0)) = demand r) :
    PositiveMetricWith (pairingFromDiagram O e flip) (actualNormalizedLength O e) := by
  apply positiveMetricWith_of_rows
  · intro i
    apply div_pos (occurrenceLength_pos _)
    unfold equalAreaSide
    positivity
  · intro i
    unfold actualNormalizedLength
    rw [actual_length_pair O e flip i]
  · exact rows

/-- Pack the actual paths, actual pairing, and real row sums into the
unchanged FiniteWitness. Remaining geometry must supply the admissible
cover, tagged leaf enumeration and single-incidence row equalities. -/
def witnessFromActualRows (plan : GeneratorPlan M) (C : Cover M)
    (admissible : Admissible M C (pairingFromDiagram O e flip))
    (named : (c : Placement) → Fin (G.siteCount c) → Option ℕ)
    (siteTag : ∀ i b, named (e i).val.1
      (G.site (e i).val.1 (e i).val.2 (slotEncode (flip i) b)) =
        some ((leafAt M i).slot b))
    (rows : ∀ r : ℕ, r < M.rows →
      (∑ i : Fin M.leaves.length, actualNormalizedLength O e i *
        (if (leafAt M i).row = r then ((leafAt M i).sign : ℝ) else 0)) = demand r) :
    FiniteWitness D sharedModels where
  diagram := G
  model := M
  listed := plan.mem
  cover := C
  pairing := pairingFromDiagram O e flip
  admissible := admissible
  overlap := O
  edgeOf := fun i => (e i).val
  edgeOfInjective := fun _ _ h => e.injective (Subtype.ext h)
  allLeaves := by
    intro a
    constructor
    · intro ha
      let x : FixedOf O.twin := ⟨a,ha⟩
      exact ⟨e.symm x, congrArg Subtype.val (e.apply_symm_apply x)⟩
    · rintro ⟨i,hi⟩
      rw [← hi]
      exact (e i).property
  encodeFlip := flip
  path := fun i => occurrencePath O (e i)
  pathStart := fun i => occurrencePath_start O (e i)
  pathFinish := pairingFromDiagram_pathFinish O e flip
  pathSlots := by
    intro i b
    exact pairingFromDiagram_pathSlots O e flip i b
  namedSite := named
  siteTag := siteTag
  actualMetric := actualMetric_from_rows O e flip rows
  equalLength := fun i => (actual_length_pair O e flip i).symm

end CurvedDudeney.Delta
