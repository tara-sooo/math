import CurvedDudeney.Epsilon.FastCover
import CurvedDudeney.Epsilon.CoverDual

set_option autoImplicit false
namespace CurvedDudeney.Epsilon

def fastAllowedPair (M : Model) (bs : List (SearchBlock M))
    (i j : Fin M.leaves.length) (rev : Bool) : Bool :=
  [false,true].all (fun bit =>
    let v := (leafAt M i).slot bit
    let w := (leafAt M j).slot (if rev then !bit else bit)
    bs.any (fun B => B.mask.testBit v && B.mask.testBit w &&
      decide (B.rank ≠ 1 ∨ v ≠ w)))

theorem fastAllowedPair_eq (M : Model) (bs : List (SearchBlock M))
    (i j : Fin M.leaves.length) (rev : Bool) :
    fastAllowedPair M bs i j rev = allowedPair M (bs.map SearchBlock.sites) i j rev := by
  simp [fastAllowedPair,allowedPair,List.any_map,Function.comp_def,maskHas_eq,SearchBlock.rank_eq]

def fastPartitionPositive (M : Model) (bs : List (SearchBlock M)) : Bool :=
  bs.any (fun B => decide (1 < B.rank) && touchesBlock M B.sites)

theorem fastPartitionPositive_eq (M : Model) (bs : List (SearchBlock M)) :
    fastPartitionPositive M bs = partitionPositive M (bs.map SearchBlock.sites) := by
  simp [fastPartitionPositive,partitionPositive,List.any_map,Function.comp_def,SearchBlock.rank_eq]

def fastPaletteReject (M : Model) (bs : List (SearchBlock M))
    (ps : List (PairCode M)) : Bool :=
  let es := siteEdges M ps
  let labels := labelsFor M.degrees.length es
  labelsPreserve labels es &&
    bs.any (fun B => decide (B.rank < (blockLabelCount M B.sites labels : ℤ)))

theorem fastPaletteReject_eq (M : Model) (bs : List (SearchBlock M)) (ps : List (PairCode M)) :
    fastPaletteReject M bs ps = paletteReject M (bs.map SearchBlock.sites) ps := by
  simp [fastPaletteReject,paletteReject,List.any_map,Function.comp_def,SearchBlock.rank_eq]

/-- Store the allowed bits for each leaf pair. All actual pairings
remain admitted; cache entries are computed from the original test. -/
def optionMask (M : Model) (bs : List (SearchBlock M))
    (i : Fin M.leaves.length) : ℕ :=
  ((List.finRange M.leaves.length).flatMap (fun j =>
    [false,true].filterMap (fun rev =>
      if fastAllowedPair M bs i j rev then
        some (2*j.val + rev.toNat) else none))).foldr
    (fun k s => (2 ^ k) ||| s) 0

theorem codeMask_bit (xs : List ℕ) (k : ℕ) (h : k ∈ xs) :
    (xs.foldr (fun i s => (2 ^ i) ||| s) 0).testBit k = true := by
  induction xs with
  | nil => simp at h
  | cons a xs ih =>
    rcases List.mem_cons.mp h with rfl | h
    · simp [Nat.testBit_or]
    · simp [Nat.testBit_or,ih h]

def optionMasks (M : Model) (bs : List (SearchBlock M)) :
    List ℕ :=
  List.ofFn (optionMask M bs)

def allowedCached (M : Model) (masks : List ℕ)
    (i j : Fin M.leaves.length) (rev : Bool) : Bool :=
  masks[i.val]!.testBit (2*j.val+rev.toNat)

theorem allowedCached_of_allowed (M : Model) (bs : List (SearchBlock M))
    (i j : Fin M.leaves.length) (rev : Bool)
    (h : fastAllowedPair M bs i j rev = true) :
    allowedCached M (optionMasks M bs) i j rev = true := by
  have hi : i.val < (optionMasks M bs).length := by simp [optionMasks]
  unfold allowedCached
  rw [getElem!_pos (optionMasks M bs) i.val hi]
  simp only [optionMasks,List.getElem_ofFn]
  unfold optionMask
  apply codeMask_bit
  apply List.mem_flatMap.mpr
  refine ⟨j,by simp,?_⟩
  apply List.mem_filterMap.mpr
  refine ⟨rev,by cases rev <;> simp,?_⟩
  simp [h]

/-- Structural insertion sort, so reduction never needs a well-founded
recursion proof. Only the ordering of the search changes. -/
def pivotInsert {α : Type} (score : α → ℕ) (a : α) : List α → List α
  | [] => [a]
  | b :: bs =>
    if score a ≤ score b then a :: b :: bs else b :: pivotInsert score a bs

theorem pivotInsert_perm {α : Type} (score : α → ℕ) (a : α) (xs : List α) :
    (pivotInsert score a xs).Perm (a :: xs) := by
  induction xs with
  | nil => exact List.Perm.refl _
  | cons b bs ih =>
    unfold pivotInsert
    split
    · exact List.Perm.refl _
    · exact (List.Perm.cons b ih).trans (List.Perm.swap a b bs)

def pivotSort {α : Type} (score : α → ℕ) : List α → List α
  | [] => []
  | a :: xs => pivotInsert score a (pivotSort score xs)

theorem pivotSort_perm {α : Type} (score : α → ℕ) (xs : List α) :
    (pivotSort score xs).Perm xs := by
  induction xs with
  | nil => exact List.Perm.nil
  | cons a xs ih =>
    exact (pivotInsert_perm score a (pivotSort score xs)).trans (List.Perm.cons a ih)

def pivotOrder (M : Model) (masks : List ℕ) : List (Fin M.leaves.length) :=
  pivotSort (fun a => (List.range (2*M.leaves.length)).countP (masks[a.val]!.testBit ·))
    (List.finRange M.leaves.length)

theorem pivotOrder_perm (M : Model) (masks : List ℕ) :
    (pivotOrder M masks).Perm (List.finRange M.leaves.length) :=
  pivotSort_perm _ _

theorem pivotOrder_mem (M : Model) (masks : List ℕ) (i : Fin M.leaves.length) :
    i ∈ pivotOrder M masks := (pivotOrder_perm M masks).mem_iff.mpr (by simp)

def finishCover (M : Model) (wf : M.WellFormed)
    (blocks : List (SearchBlock M)) : Bool :=
  let masks := optionMasks M blocks
  !fastPartitionPositive M blocks ||
    coverDualReject M wf (allowedCached M masks) ||
    pairCheck (allowedCached M masks) (eventsCheck M)
      (fun ps => certifiedReject M wf ps || fastPaletteReject M blocks ps)
      M.leaves.length (pivotOrder M masks) []

theorem finishCover_sound (M : Model) (C : Cover M) (P : Pairing M)
    (ha : Admissible M C P) (hm : PositiveMetric P)
    (blocks : List (SearchBlock M))
    (hfib : ∀ B ∈ blocks, ∃ a, IsFiber (List.finRange M.degrees.length) C.block a B.sites)
    (hcov : ∀ i, ∃ B ∈ blocks, i ∈ B.sites)
    (h : finishCover M ha.1 blocks = true) : Events P := by
  let bs := blocks.map SearchBlock.sites
  let masks := optionMasks M blocks
  have hf : ∀ B ∈ bs, ∃ a, IsFiber (List.finRange M.degrees.length) C.block a B := by
    intro B hB
    obtain ⟨A,hA,rfl⟩ := List.mem_map.mp hB
    exact hfib A hA
  have hc : ∀ i, ∃ B ∈ bs, i ∈ B := by
    intro i
    obtain ⟨B,hB,hi⟩ := hcov i
    exact ⟨B.sites,List.mem_map.mpr ⟨B,hB,rfl⟩,hi⟩
  have hp : fastPartitionPositive M blocks = true := by
    rw [fastPartitionPositive_eq]
    exact partitionPositive_of_admissible M C P ha bs hf hc
  have hallow : ∀ i, allowedCached M masks i (P.mate i) (P.reverseEnds i) = true := by
    intro i
    apply allowedCached_of_allowed
    rw [fastAllowedPair_eq]
    exact allowedPair_of_admissible M C P ha bs hf hc i
  change (!fastPartitionPositive M blocks ||
    coverDualReject M ha.1 (allowedCached M masks) ||
    pairCheck (allowedCached M masks) (eventsCheck M)
      (fun ps => certifiedReject M ha.1 ps || fastPaletteReject M blocks ps)
      M.leaves.length (pivotOrder M masks) []) = true at h
  simp only [hp,Bool.not_true,Bool.false_or,Bool.or_eq_true] at h
  rcases h with hd | h
  · exact False.elim (coverDualReject_sound M P ha.1 (allowedCached M masks) hallow hd hm)
  apply pairCheck_sound M P (allowedCached M masks) (eventsCheck M)
    (fun ps => certifiedReject M ha.1 ps || fastPaletteReject M blocks ps)
    (Events P)
    hallow
    (fun ps hmatch he => eventsCheck_sound M P ps hmatch he)
    (fun ps henc hf' => by
      simp only [Bool.or_eq_true] at hf'
      rcases hf' with hdual | hbad
      · exact False.elim (certifiedReject_sound M P ha.1 ps henc hdual hm)
      · rw [fastPaletteReject_eq] at hbad
        exact False.elim (paletteReject_sound M C P ha bs hf ps henc hbad))
    M.leaves.length (pivotOrder M masks) []
    (by rw [(pivotOrder_perm M masks).length_eq]; simp)
    (fun i _ => pivotOrder_mem M masks (P.mate i))
    (by simp [Matches]) (fun i => Or.inl (pivotOrder_mem M masks i)) h

def fastCheckModel (M : Model) : Bool :=
  if h : wfCheck M = true then
    coverScan M (finishCover M ((wfCheck_iff M).mp h)) M.degrees.length
      (List.finRange M.degrees.length) [] (blockCatalog M)
  else true

theorem fastCheckModel_sound (M : Model)
    (h : fastCheckModel M = true) (C : Cover M) (P : Pairing M)
    (ha : Admissible M C P) (hm : PositiveMetric P) : Events P := by
  have hw := (wfCheck_iff M).mpr ha.1
  unfold fastCheckModel at h
  rw [dif_pos hw] at h
  apply coverScan_sound M C P ha (finishCover M ha.1) (Events P)
    (finishCover_sound M C P ha hm) M.degrees.length
    (List.finRange M.degrees.length) [] (blockCatalog M)
    (by simp) (by simp) (by simp) (by simp)
    (fun a _ => (fiber_in_catalog M C P ha a).1) h

def fastSharedCheck : Bool := sharedModels.all fastCheckModel

theorem fastSharedCheckerSound (h : fastSharedCheck = true) :
    FiniteClaim sharedModels Admissible := by
  intro M hM C P ha hm
  exact fastCheckModel_sound M (List.all_eq_true.mp h M hM) C P ha hm

#print axioms fastCheckModel_sound
#print axioms fastSharedCheckerSound

end CurvedDudeney.Epsilon
