import CurvedDudeney.Epsilon.Compact

set_option autoImplicit false
namespace CurvedDudeney.Epsilon
open scoped BigOperators

/-- Enumerate target-weight sublists, discarding a branch when the
remaining signed weights cannot reach the target. -/
def lowerWeight {α : Type} (w : α → ℤ) (xs : List α) : ℤ :=
  (xs.map (fun a => min (w a) 0)).sum

def upperWeight {α : Type} (w : α → ℤ) (xs : List α) : ℤ :=
  (xs.map (fun a => max (w a) 0)).sum

def subsetWeight {α : Type} (w : α → ℤ) (xs : List α) : ℤ :=
  (xs.map w).sum

def weightSearch {α : Type} (w : α → ℤ) :
    List α → ℤ → ℤ → ℤ → List (List α)
  | [], _, _, t => if t = 0 then [[]] else []
  | a :: xs, low, high, t =>
    if t < low ∨ high < t then [] else
      let l := low - min (w a) 0
      let u := high - max (w a) 0
      weightSearch w xs l u t ++
        (weightSearch w xs l u (t - w a)).map (fun s => a :: s)

theorem subsetWeight_bounds {α : Type} (w : α → ℤ) (xs : List α) (p : α → Bool) :
    lowerWeight w xs ≤ subsetWeight w (xs.filter p) ∧
    subsetWeight w (xs.filter p) ≤ upperWeight w xs := by
  induction xs with
  | nil => simp [lowerWeight,upperWeight,subsetWeight]
  | cons a xs ih =>
    have h₁ := min_le_left (w a) 0
    have h₂ := min_le_right (w a) 0
    have h₃ := le_max_left (w a) 0
    have h₄ := le_max_right (w a) 0
    cases h : p a <;>
      simp only [List.filter_cons,h, Bool.false_eq_true, if_false, if_true,
        lowerWeight,upperWeight,subsetWeight,List.map_cons,List.sum_cons] at ih ⊢ <;>
      omega

theorem weightSearch_complete {α : Type} (w : α → ℤ) (xs : List α)
    (p : α → Bool) :
    xs.filter p ∈ weightSearch w xs (lowerWeight w xs) (upperWeight w xs)
      (subsetWeight w (xs.filter p)) := by
  induction xs with
  | nil => simp [weightSearch,subsetWeight]
  | cons a xs ih =>
    have hb := subsetWeight_bounds w (a :: xs) p
    have hn : ¬ (subsetWeight w ((a :: xs).filter p) < lowerWeight w (a :: xs) ∨
      upperWeight w (a :: xs) < subsetWeight w ((a :: xs).filter p)) := by
      omega
    have hl : lowerWeight w (a :: xs) - min (w a) 0 = lowerWeight w xs := by
      simp [lowerWeight]
    have hu : upperWeight w (a :: xs) - max (w a) 0 = upperWeight w xs := by
      simp [upperWeight]
    rw [weightSearch]
    simp only [if_neg hn,hl,hu,List.mem_append,List.mem_map]
    cases h : p a with
    | false =>
      left
      simpa [List.filter_cons,h] using ih
    | true =>
      right
      refine ⟨xs.filter p,?_,by simp [h]⟩
      simpa [List.filter_cons,h,subsetWeight] using ih

theorem sumList_finset {α : Type} [DecidableEq α] (w : α → ℤ)
    (xs : List α) (hn : xs.Nodup) :
    subsetWeight w xs = ∑ i ∈ xs.toFinset, w i := by
  induction xs with
  | nil => simp [subsetWeight]
  | cons a rest ih =>
    obtain ⟨ha,hr⟩ := List.nodup_cons.mp hn
    have ha' : a ∉ rest.toFinset := by simpa using ha
    simp only [subsetWeight,List.map_cons,List.sum_cons,List.toFinset_cons,
      Finset.sum_insert ha']
    exact congrArg (fun z => w a + z) (ih hr)

def maskOf {n : ℕ} (xs : List (Fin n)) : ℕ :=
  xs.foldr (fun i k => (2 ^ i.val) ||| k) 0

theorem maskOf_bit {n : ℕ} (xs : List (Fin n)) (k : ℕ) :
    (maskOf xs).testBit k = true ↔ ∃ i ∈ xs, i.val = k := by
  induction xs with
  | nil => simp [maskOf]
  | cons a xs ih =>
    change ((2 ^ a.val) ||| maskOf xs).testBit k = true ↔ _
    simp only [Nat.testBit_or,Nat.testBit_two_pow,Bool.or_eq_true,decide_eq_true_eq,ih,
      List.mem_cons]
    constructor
    · rintro (h | ⟨i,hi,hk⟩)
      · exact ⟨a,Or.inl rfl,h⟩
      · exact ⟨i,Or.inr hi,hk⟩
    · rintro ⟨i,hi,hk⟩
      rcases hi with rfl | hi
      · exact Or.inl hk
      · exact Or.inr ⟨i,hi,hk⟩

theorem maskOf_subset {n : ℕ} (xs ys : List (Fin n))
    (h : ∀ i ∈ xs, i ∈ ys) : maskOf xs &&& maskOf ys = maskOf xs := by
  apply Nat.eq_of_testBit_eq
  intro k
  rw [Nat.testBit_and]
  cases hbit : (maskOf xs).testBit k with
  | false => rfl
  | true =>
    obtain ⟨i,hi,hk⟩ := (maskOf_bit xs k).mp hbit
    have hy := (maskOf_bit ys k).mpr ⟨i,h i hi,hk⟩
    rw [hy]
    rfl

theorem maskOf_mem {n : ℕ} (xs : List (Fin n)) (i : Fin n) (hi : i ∈ xs) :
    (maskOf xs).testBit i.val = true :=
  (maskOf_bit xs i.val).mpr ⟨i,hi,rfl⟩

/-- A block record caches the mask and rank. The original tagged indices
remain available for the proved cover/palette predicates. -/
structure SearchBlock (M : Model) where
  sites : List (Fin M.degrees.length)
  mask : ℕ
  rank : ℤ
  mask_eq : mask = maskOf sites
  rank_eq : rank = blockRank M sites

def packBlock (M : Model) (B : List (Fin M.degrees.length)) : SearchBlock M :=
  ⟨B,maskOf B,blockRank M B,rfl,rfl⟩

theorem maskHas_eq (M : Model) (B : SearchBlock M) (v : ℕ) :
    B.mask.testBit v = blockHas B.sites v := by
  apply bool_eq_of_true_iff
  rw [B.mask_eq,maskOf_bit]
  simp [blockHas,List.any_eq_true]

def betweenFast (M : Model) (A B : SearchBlock M) : ℕ :=
  (M.leaves.filter (fun e =>
    (A.mask.testBit e.start && B.mask.testBit e.finish) ||
    (A.mask.testBit e.finish && B.mask.testBit e.start))).length

theorem betweenFast_eq (M : Model) (A B : SearchBlock M) :
    betweenFast M A B = blockBetween M A.sites B.sites := by
  simp [betweenFast,blockBetween,maskHas_eq]

def compatibleFast (M : Model) (A B : SearchBlock M) : Bool :=
  decide (betweenFast M A B % 2 = 0)

theorem compatibleFast_eq (M : Model) (A B : SearchBlock M) :
    compatibleFast M A B = blocksCompatible M A.sites B.sites := by
  simp [compatibleFast,blocksCompatible,betweenFast_eq]

def chargeAt (M : Model) (i : Fin M.degrees.length) : ℤ := M.charges[i.val]!

def blockCatalog (M : Model) : List (SearchBlock M) :=
  let xs := List.finRange M.degrees.length
  let w := chargeAt M
  ((weightSearch w xs (lowerWeight w xs) (upperWeight w xs) 0).filter
    (fun B => !B.isEmpty && blockGood M B)).map (packBlock M)

/-- Every actual fiber occurs in the charge-pruned block catalog. -/
theorem fiber_in_catalog (M : Model) (C : Cover M) (P : Pairing M)
    (ha : Admissible M C P) (a : Fin M.degrees.length) :
    let B := (List.finRange M.degrees.length).filter
      (fun i => decide (C.block i = C.block a))
    packBlock M B ∈ blockCatalog M ∧
      IsFiber (List.finRange M.degrees.length) C.block a B := by
  let all := List.finRange M.degrees.length
  let p := fun i => decide (C.block i = C.block a)
  let B := all.filter p
  have hf : IsFiber all C.block a B := by
    intro i
    simp [B,p]
  have haB : a ∈ B := (hf a).mpr ⟨by simp [all],rfl⟩
  have hn : B.Nodup := (List.nodup_finRange _).filter _
  have hw : subsetWeight (chargeAt M) B = 0 := by
    rw [sumList_finset _ _ hn]
    change blockCharge M B = 0
    rw [fiber_charge M C a B hf]
    exact (ha.2.1 _ ⟨a,rfl⟩).1
  have hgood := blockGood_of_admissible M C P ha a B hf
  have hsearch := weightSearch_complete (chargeAt M) all p
  change B ∈ weightSearch (chargeAt M) all (lowerWeight (chargeAt M) all)
    (upperWeight (chargeAt M) all) (subsetWeight (chargeAt M) B) at hsearch
  rw [hw] at hsearch
  refine ⟨?_,hf⟩
  apply List.mem_map.mpr
  refine ⟨B,List.mem_filter.mpr ⟨hsearch,?_⟩,rfl⟩
  cases hB : B with
  | nil => rw [hB] at haB; simp at haB
  | cons b bs =>
    simp only [List.isEmpty_cons,Bool.not_false,Bool.true_and]
    exact hB ▸ hgood

/-- Stream all partitions. The catalog is progressively restricted to the
remaining sites; parity against already chosen blocks is checked before
descending. No output list of complete covers is materialized. -/
def coverScan (M : Model) (finish : List (SearchBlock M) → Bool) :
    ℕ → List (Fin M.degrees.length) → List (SearchBlock M) →
      List (SearchBlock M) → Bool
  | 0, xs, prev, _ => xs.isEmpty && finish prev
  | _+1, [], prev, _ => finish prev
  | fuel+1, a :: xs, prev, pool =>
    let remaining := maskOf (a :: xs)
    pool.all fun B =>
      if B.mask.testBit a.val && (B.mask &&& remaining == B.mask) &&
          prev.all (fun A => compatibleFast M B A) then
        let rest := xs.filter (fun i => !B.mask.testBit i.val)
        coverScan M finish fuel rest (B :: prev)
          (pool.filter (fun A => A.mask &&& B.mask == 0))
      else true

theorem maskOf_disjoint {n : ℕ} (xs ys : List (Fin n))
    (h : ∀ i ∈ xs, i ∉ ys) : maskOf xs &&& maskOf ys = 0 := by
  apply Nat.eq_of_testBit_eq
  intro k
  rw [Nat.testBit_and,Nat.zero_testBit]
  cases hbit : (maskOf xs).testBit k with
  | false => rfl
  | true =>
    obtain ⟨i,hi,hk⟩ := (maskOf_bit xs k).mp hbit
    cases hy : (maskOf ys).testBit k with
    | false => rfl
    | true =>
      obtain ⟨j,hj,hj'⟩ := (maskOf_bit ys k).mp hy
      have he : i = j := Fin.ext (hk.trans hj'.symm)
      exact False.elim (h i hi (he.symm ▸ hj))

theorem mask_mem_iff {n : ℕ} (xs : List (Fin n)) (i : Fin n) :
    (maskOf xs).testBit i.val = true ↔ i ∈ xs := by
  rw [maskOf_bit]
  constructor
  · rintro ⟨j,hj,h⟩
    exact (Fin.ext h : j = i) ▸ hj
  · intro hi
    exact ⟨i,hi,rfl⟩

/-- The pruned search follows the fibers of the *same* admissible cover.
The pool invariant says that all still-needed canonical fiber lists survive. -/
theorem coverScan_sound (M : Model) (C : Cover M) (P : Pairing M)
    (ha : Admissible M C P) (finish : List (SearchBlock M) → Bool)
    (Goal : Prop)
    (hfinish : ∀ prev,
      (∀ B ∈ prev, ∃ a, IsFiber (List.finRange M.degrees.length) C.block a B.sites) →
      (∀ i, ∃ B ∈ prev, i ∈ B.sites) → finish prev = true → Goal)
    (fuel : ℕ) (xs : List (Fin M.degrees.length))
    (prev pool : List (SearchBlock M))
    (hlen : xs.length ≤ fuel)
    (hclosed : ∀ i ∈ xs, ∀ j, C.block j = C.block i → j ∈ xs)
    (hprev : ∀ B ∈ prev, ∃ a, a ∉ xs ∧
      IsFiber (List.finRange M.degrees.length) C.block a B.sites)
    (hcov : ∀ i, i ∈ xs ∨ ∃ B ∈ prev, i ∈ B.sites)
    (hpool : ∀ a ∈ xs, packBlock M ((List.finRange M.degrees.length).filter
      (fun i => decide (C.block i = C.block a))) ∈ pool)
    (hcheck : coverScan M finish fuel xs prev pool = true) : Goal := by
  induction fuel generalizing xs prev pool with
  | zero =>
    cases xs with
    | cons a xs => simp at hlen
    | nil =>
      apply hfinish prev
      · intro B hB
        obtain ⟨a,_,hf⟩ := hprev B hB
        exact ⟨a,hf⟩
      · intro i
        simpa using hcov i
      · simpa [coverScan] using hcheck
  | succ fuel ih =>
    cases xs with
    | nil =>
      apply hfinish prev
      · intro B hB
        obtain ⟨a,_,hf⟩ := hprev B hB
        exact ⟨a,hf⟩
      · intro i
        simpa using hcov i
      · simpa [coverScan] using hcheck
    | cons a xs =>
      let all := List.finRange M.degrees.length
      let S := all.filter (fun i => decide (C.block i = C.block a))
      let B := packBlock M S
      have hB : B ∈ pool := hpool a (by simp)
      have hf : IsFiber all C.block a S := by
        intro i
        simp [S]
      have hS (i : Fin M.degrees.length) : i ∈ S ↔ C.block i = C.block a := by
        rw [hf i]
        simp [all]
      have haS : a ∈ S := (hS a).mpr rfl
      have hsub : ∀ i ∈ S, i ∈ a :: xs := fun i hi =>
        hclosed a (by simp) i ((hS i).mp hi)
      have hbit : B.mask.testBit a.val = true := maskOf_mem S a haS
      have hsubset : B.mask &&& maskOf (a :: xs) = B.mask :=
        maskOf_subset S (a :: xs) hsub
      have hcross : prev.all (fun A => compatibleFast M B A) = true := by
        apply List.all_eq_true.mpr
        intro A hA
        obtain ⟨b,_,hfb⟩ := hprev A hA
        rw [compatibleFast_eq]
        exact blocksCompatible_of_admissible M C P ha a b S A.sites hf hfb
      let rem := xs.filter (fun i => !B.mask.testBit i.val)
      let pool' := pool.filter (fun A => A.mask &&& B.mask == 0)
      have hrem (i : Fin M.degrees.length) :
          i ∈ rem ↔ i ∈ a :: xs ∧ C.block i ≠ C.block a := by
        have hb : B.mask.testBit i.val = true ↔ i ∈ S := mask_mem_iff S i
        have he : (!B.mask.testBit i.val) = true ↔ C.block i ≠ C.block a := by
          have hh : B.mask.testBit i.val = true ↔ C.block i = C.block a := hb.trans (hS i)
          constructor
          · intro hn heq
            have ht := hh.mpr heq
            rw [ht] at hn
            contradiction
          · intro hn
            cases ht : B.mask.testBit i.val with
            | false => rfl
            | true => exact (hn (hh.mp ht)).elim
        simp only [rem,List.mem_filter,List.mem_cons,he]
        constructor
        · rintro ⟨hi,hn⟩
          exact ⟨Or.inr hi,hn⟩
        · rintro ⟨hi,hn⟩
          rcases hi with rfl | hi
          · exact (hn rfl).elim
          · exact ⟨hi,hn⟩
      have hl : rem.length ≤ fuel := by
        have hh : rem.length ≤ xs.length := List.length_filter_le ..
        simp at hlen
        omega
      have hcl : ∀ i ∈ rem, ∀ j, C.block j = C.block i → j ∈ rem := by
        intro i hi j hj
        obtain ⟨hi',hn⟩ := (hrem i).mp hi
        exact (hrem j).mpr ⟨hclosed i hi' j hj,fun he => hn (hj.symm.trans he)⟩
      have hp : ∀ A ∈ B :: prev, ∃ i, i ∉ rem ∧ IsFiber all C.block i A.sites := by
        intro A hA
        rcases List.mem_cons.mp hA with rfl | hA
        · exact ⟨a,fun h => ((hrem a).mp h).2 rfl,hf⟩
        · obtain ⟨i,hn,hi⟩ := hprev A hA
          exact ⟨i,fun h => hn ((hrem i).mp h).1,hi⟩
      have hcv : ∀ i, i ∈ rem ∨ ∃ A ∈ B :: prev, i ∈ A.sites := by
        intro i
        rcases hcov i with hi | ⟨A,hA,hi⟩
        · by_cases he : C.block i = C.block a
          · exact Or.inr ⟨B,by simp,(hS i).mpr he⟩
          · exact Or.inl ((hrem i).mpr ⟨hi,he⟩)
        · exact Or.inr ⟨A,by simp [hA],hi⟩
      have hpl : ∀ i ∈ rem, packBlock M (all.filter
          (fun j => decide (C.block j = C.block i))) ∈ pool' := by
        intro i hi
        obtain ⟨hi',hne⟩ := (hrem i).mp hi
        apply List.mem_filter.mpr
        refine ⟨hpool i hi',?_⟩
        apply beq_iff_eq.mpr
        apply maskOf_disjoint
        intro j hj hjs
        have hji : C.block j = C.block i := of_decide_eq_true (List.mem_filter.mp hj).2
        exact hne (hji.symm.trans ((hS j).mp hjs))
      have hnext := List.all_eq_true.mp hcheck B hB
      change (if B.mask.testBit a.val && (B.mask &&& maskOf (a :: xs) == B.mask) &&
          prev.all (fun A => compatibleFast M B A) then
        coverScan M finish fuel rem (B :: prev) pool' else true) = true at hnext
      simp only [hbit,hsubset,beq_self_eq_true,hcross,Bool.and_self,if_true] at hnext
      exact ih rem (B :: prev) pool' hl hcl hp hcv hpl hnext

#print axioms weightSearch_complete
#print axioms fiber_in_catalog
#print axioms coverScan_sound

end CurvedDudeney.Epsilon
