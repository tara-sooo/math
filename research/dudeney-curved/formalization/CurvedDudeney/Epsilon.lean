import CurvedDudeney.Contracts
import CurvedDudeney.RawFinite
import CurvedDudeney.Epsilon.GeneratedSamples
import CurvedDudeney.Epsilon.GeneratedModels
import CurvedDudeney.Epsilon.Certificates9

set_option autoImplicit false
namespace CurvedDudeney.Epsilon
open scoped BigOperators
noncomputable section

def CheckerSound (models : List Model) (check : Bool) : Prop :=
  check = true → FiniteClaim models Admissible

/-- Row membership follows from the shared model contract. -/
def rowIndex (M : Model) (wf : M.WellFormed) (i : Fin M.leaves.length) :
    Fin M.rows := ⟨(leafAt M i).row, by
  obtain ⟨_, _, _, h⟩ := wf
  exact (h (leafAt M i) (List.get_mem M.leaves i)).2.2.2.1⟩

/-- A column is counted only for the smaller mate index in the metric sum. -/
def column (M : Model) (P : Pairing M) (i : Fin M.leaves.length)
    (r : Fin M.rows) : ℝ :=
  (if (leafAt M i).row = r.val then ((leafAt M i).sign : ℝ) else 0) +
  (if (leafAt M (P.mate i)).row = r.val then ((leafAt M (P.mate i)).sign : ℝ) else 0)

def coefficient (M : Model) (P : Pairing M) (wf : M.WellFormed)
    (y : Fin M.rows → ℤ) (i : Fin M.leaves.length) : ℝ :=
  ((leafAt M i).sign : ℝ) * (y (rowIndex M wf i) : ℝ) +
  ((leafAt M (P.mate i)).sign : ℝ) * (y (rowIndex M wf (P.mate i)) : ℝ)

theorem coefficient_mate (M : Model) (P : Pairing M) (wf : M.WellFormed)
    (y : Fin M.rows → ℤ) (i : Fin M.leaves.length) :
    coefficient M P wf y (P.mate i) = coefficient M P wf y i := by
  simp [coefficient, P.involution, add_comm]

theorem weighted_column (M : Model) (P : Pairing M) (wf : M.WellFormed)
    (y : Fin M.rows → ℤ) (i : Fin M.leaves.length) :
    (∑ r : Fin M.rows, (y r : ℝ) * column M P i r) =
      coefficient M P wf y i := by
  classical
  have hr (j : Fin M.leaves.length) (r : Fin M.rows) :
      (leafAt M j).row = r.val ↔ rowIndex M wf j = r := by
    change (rowIndex M wf j).val = r.val ↔ rowIndex M wf j = r
    exact ⟨Fin.ext, fun h => congrArg Fin.val h⟩
  simp [column, coefficient, hr, mul_add, mul_ite, Finset.sum_add_distrib,
    mul_comm]

theorem dual_demand_identity (M : Model) (P : Pairing M) (wf : M.WellFormed)
    (y : Fin M.rows → ℤ) (L : Fin M.leaves.length → ℝ)
    (hm : PositiveMetricWith P L) :
    DualDemand y = ∑ i : Fin M.leaves.length,
      if i.val < (P.mate i).val then L i * coefficient M P wf y i else 0 := by
  classical
  unfold DualDemand
  calc
    _ = ∑ r : Fin M.rows, (y r : ℝ) *
        (∑ i : Fin M.leaves.length,
          if i.val < (P.mate i).val then L i * column M P i r else 0) := by
      apply Finset.sum_congr rfl
      intro r _
      have h := hm.2.2 r.val r.isLt
      change (∑ i : Fin M.leaves.length,
        if i.val < (P.mate i).val then L i * column M P i r else 0) =
          demand r.val at h
      rw [h]
    _ = ∑ i : Fin M.leaves.length, ∑ r : Fin M.rows,
        if i.val < (P.mate i).val then L i * ((y r : ℝ) * column M P i r)
        else 0 := by
      simp only [Finset.mul_sum, mul_ite, mul_zero]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro r _
      split <;> ring
    _ = _ := by
      apply Finset.sum_congr rfl
      intro i _
      by_cases h : i.val < (P.mate i).val
      · simp only [h, if_true, ← Finset.mul_sum, weighted_column M P wf y i]
      · simp [h]

/-- Real soundness of the integer dual, including the strict zero-demand case. -/
theorem dualSound : DualSound := by
  intro M P y wf hc hm
  obtain ⟨L, hL⟩ := hm
  have hn (i : Fin M.leaves.length) : 0 ≤ coefficient M P wf y i := by
    have h := hc.1.2 i (rowIndex M wf i) (rowIndex M wf (P.mate i)) rfl rfl
    unfold coefficient
    exact_mod_cast h
  let term (i : Fin M.leaves.length) : ℝ :=
    if i.val < (P.mate i).val then L i * coefficient M P wf y i else 0
  have ht (i : Fin M.leaves.length) : 0 ≤ term i := by
    unfold term
    split
    · exact mul_nonneg (hL.1 i).le (hn i)
    · exact le_rfl
  have he : DualDemand y = ∑ i : Fin M.leaves.length, term i :=
    dual_demand_identity M P wf y L hL
  rcases hc.2 with hneg | ⟨hz, i, a, b, ha, hb, hpos⟩
  · have hs : 0 ≤ ∑ i : Fin M.leaves.length, term i :=
      Finset.sum_nonneg (fun i _ => ht i)
    linarith
  · have ha' : rowIndex M wf i = a := Fin.ext ha
    have hb' : rowIndex M wf (P.mate i) = b := Fin.ext hb
    have hp : 0 < coefficient M P wf y i := by
      unfold coefficient
      rw [ha', hb']
      exact_mod_cast hpos
    have hne : i.val ≠ (P.mate i).val := by
      intro h
      exact P.noFixed i (Fin.ext h.symm)
    have hj : ∃ j : Fin M.leaves.length, 0 < term j := by
      rcases lt_or_gt_of_ne hne with h | h
      · refine ⟨i, ?_⟩
        change 0 < (if i.val < (P.mate i).val then L i * coefficient M P wf y i else 0)
        rw [if_pos h]
        exact mul_pos (hL.1 i) hp
      · have hh : (P.mate i).val < (P.mate (P.mate i)).val := by
          simpa only [P.involution] using h
        have hp' : 0 < coefficient M P wf y (P.mate i) := by
          rw [coefficient_mate]
          exact hp
        refine ⟨P.mate i, ?_⟩
        change 0 < (if (P.mate i).val < (P.mate (P.mate i)).val then
          L (P.mate i) * coefficient M P wf y (P.mate i) else 0)
        rw [if_pos hh]
        exact mul_pos (hL.1 (P.mate i)) hp'
    obtain ⟨j, hj⟩ := hj
    have hs : term j ≤ ∑ i : Fin M.leaves.length, term i :=
      Finset.single_le_sum (fun i _ => ht i) (Finset.mem_univ j)
    linarith

/-- Integration step: each admissible candidate either has the three events
or carries a checked dual. No assumption of metric feasibility is used in
the certificate enumeration. -/
theorem finiteClaim_of_certificates (models : List Model)
    (certificates : ∀ M ∈ models, ∀ (C : Cover M) (P : Pairing M),
      Admissible M C P → Events P ∨ ∃ y : Fin M.rows → ℤ, DualCertificate P y) :
    FiniteClaim models Admissible := by
  intro M hM C P ha hm
  rcases certificates M hM C P ha with he | ⟨y, hy⟩
  · exact he
  · exact False.elim (dualSound M P y ha.1 hy hm)


/-- The exact normalized side ratio lies strictly between the two rational endpoints. -/
theorem side_ratio_bounds : (3 : ℝ) / 2 < UnitSquareSide ∧ UnitSquareSide < 2 := by
  have hs : 0 ≤ Real.sqrt (3 : ℝ) := Real.sqrt_nonneg _
  have hs2 : (Real.sqrt (3 : ℝ)) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have ha : 0 < equalAreaSide := by
    unfold equalAreaSide
    positivity
  have ha2 : equalAreaSide ^ 2 = Real.sqrt (3 : ℝ) := by
    unfold equalAreaSide
    exact Real.sq_sqrt hs
  have hslo : 1 < Real.sqrt (3 : ℝ) := by
    by_contra! h
    nlinarith [mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ 1 + Real.sqrt (3 : ℝ) by positivity)]
  have hshi : Real.sqrt (3 : ℝ) < 16 / 9 := by
    by_contra! h
    nlinarith [mul_nonneg (sub_nonneg.mpr h)
      (show 0 ≤ Real.sqrt (3 : ℝ) + 16 / 9 by positivity)]
  have hlo : 1 < equalAreaSide := by
    by_contra! h
    nlinarith [mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ 1 + equalAreaSide by positivity)]
  have hhi : equalAreaSide < 4 / 3 := by
    by_contra! h
    nlinarith [mul_nonneg (sub_nonneg.mpr h)
      (show 0 ≤ equalAreaSide + 4 / 3 by positivity)]
  unfold UnitSquareSide
  exact ⟨(lt_div_iff₀ ha).2 (by linarith), (div_lt_iff₀ ha).2 (by linarith)⟩

/-- No rational sign-change point with these integer bounds lies in (3/2,2). -/
theorem endpoint_compatible (u v : ℤ) (_hu : -3 ≤ u ∧ u ≤ 3)
    (hv : -4 ≤ v ∧ v ≤ 4) :
    (0 ≤ 3*u+2*v ∧ 0 ≤ 2*u+v) ∨
    (3*u+2*v ≤ 0 ∧ 2*u+v ≤ 0) := by omega

/-- Integer-only test of the two possible rejection modes. -/
def demandReject (u v : ℤ) (strictColumn : Bool) : Bool :=
  decide (3*u+2*v ≤ 0) && decide (2*u+v ≤ 0) &&
    (decide (3*u+2*v < 0) || decide (2*u+v < 0) || strictColumn)

theorem demandReject_sound (u v : ℤ) (strictColumn : Bool)
    (h : demandReject u v strictColumn = true) :
    (u : ℝ) * UnitSquareSide + (v : ℝ) < 0 ∨
    (u : ℝ) * UnitSquareSide + (v : ℝ) = 0 ∧ strictColumn = true := by
  simp only [demandReject, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
  have hx : 3*u+2*v ≤ 0 := by tauto
  have hy : 2*u+v ≤ 0 := by tauto
  have hz : 3*u+2*v < 0 ∨ 2*u+v < 0 ∨ strictColumn = true := by tauto
  have hx' : 3*(u : ℝ)+2*(v : ℝ) ≤ 0 := by exact_mod_cast hx
  have hy' : 2*(u : ℝ)+(v : ℝ) ≤ 0 := by exact_mod_cast hy
  have hB := side_ratio_bounds
  have hp : 0 < 2 - UnitSquareSide := by linarith
  have hq : 0 < 2 * UnitSquareSide - 3 := by linarith
  have he : (u : ℝ)*UnitSquareSide+(v : ℝ) =
      (2-UnitSquareSide)*(3*(u : ℝ)+2*(v : ℝ)) +
      (2*UnitSquareSide-3)*(2*(u : ℝ)+(v : ℝ)) := by ring
  have h1 := mul_nonpos_of_nonneg_of_nonpos hp.le hx'
  have h2 := mul_nonpos_of_nonneg_of_nonpos hq.le hy'
  rcases hz with hz | hz | hz
  · have hz' : 3*(u : ℝ)+2*(v : ℝ) < 0 := by exact_mod_cast hz
    have hn := mul_neg_of_pos_of_neg hp hz'
    exact Or.inl (by linarith)
  · have hz' : 2*(u : ℝ)+(v : ℝ) < 0 := by exact_mod_cast hz
    have hn := mul_neg_of_pos_of_neg hq hz'
    exact Or.inl (by linarith)
  · by_cases hn : (u : ℝ)*UnitSquareSide+(v : ℝ) < 0
    · exact Or.inl hn
    · exact Or.inr ⟨by linarith, hz⟩

/-- A simple reference enumerator for vectors; no quotient of labels is assumed. -/
def vectors {α : Type} (alphabet : List α) : ℕ → List (List α)
  | 0 => [[]]
  | n+1 => alphabet.flatMap (fun a => (vectors alphabet n).map (fun xs => a :: xs))

theorem vectors_complete {α : Type} (alphabet : List α) (xs : List α)
    (h : ∀ a ∈ xs, a ∈ alphabet) :
    xs ∈ vectors alphabet xs.length := by
  induction xs with
  | nil => simp [vectors]
  | cons a xs ih =>
    have ha : a ∈ alphabet := h a (by simp)
    have hs : ∀ b ∈ xs, b ∈ alphabet := fun b hb => h b (by simp [hb])
    simp only [List.length_cons, vectors, List.mem_flatMap, List.mem_map]
    exact ⟨a, ha, xs, ih hs, rfl⟩

def coverVectors (n : ℕ) : List (List ℕ) := vectors (List.range n) n

/-- Every label map of the shared Cover occurs in the reference enumeration. -/
theorem coverVectors_complete (M : Model) (C : Cover M) :
    ∃ xs ∈ coverVectors M.degrees.length,
      xs = List.ofFn (fun i : Fin M.degrees.length => (C.block i).val) := by
  let xs := List.ofFn (fun i : Fin M.degrees.length => (C.block i).val)
  have hlen : xs.length = M.degrees.length := by simp [xs]
  have hm : ∀ a ∈ xs, a ∈ List.range M.degrees.length := by
    intro a ha
    have hh : ∃ i : Fin M.degrees.length, (C.block i).val = a := by
      simpa [xs, List.mem_ofFn] using ha
    obtain ⟨i, hi⟩ := hh
    exact List.mem_range.mpr (hi ▸ (C.block i).isLt)
  have hc := vectors_complete (List.range M.degrees.length) xs hm
  rw [hlen] at hc
  exact ⟨xs, hc, rfl⟩

/-- The recursion removes both chosen endpoints. Both endpoint bits are tried. -/
def pairLists {α : Type} [DecidableEq α] :
    ℕ → List α → List (List (α × α × Bool))
  | 0, xs => if xs.isEmpty then [[]] else []
  | _+1, [] => [[]]
  | fuel+1, a :: xs =>
      xs.flatMap (fun b => [false,true].flatMap (fun rev =>
        (pairLists fuel (xs.filter (fun i => i != a && i != b))).map
          (fun ps => (a,b,rev) :: ps)))

/-- Every partial list closed under an actual involution has an encoding among
the recursive choices. Every listed edge matches the actual mate and bit,
and every remaining leaf is represented. -/
theorem pairLists_complete (M : Model) (P : Pairing M)
    (fuel : ℕ) (xs : List (Fin M.leaves.length))
    (hlen : xs.length ≤ fuel)
    (closed : ∀ i ∈ xs, P.mate i ∈ xs) :
    ∃ ps ∈ pairLists fuel xs,
      (∀ p ∈ ps, P.mate p.1 = p.2.1 ∧ P.reverseEnds p.1 = p.2.2) ∧
      (∀ i ∈ xs, ∃ p ∈ ps, p.1 = i ∨ p.2.1 = i) := by
  induction fuel generalizing xs with
  | zero =>
    cases xs with
    | nil => exact ⟨[], by simp [pairLists], by simp, by simp⟩
    | cons a xs => simp at hlen
  | succ fuel ih =>
    cases xs with
    | nil => exact ⟨[], by simp [pairLists], by simp, by simp⟩
    | cons a rest =>
      let b := P.mate a
      have hb : b ∈ rest := by
        have h := closed a (by simp)
        simpa [b, P.noFixed] using h
      let rem := rest.filter (fun i => i != a && i != b)
      have hrem (i : Fin M.leaves.length) :
          i ∈ rem ↔ i ∈ rest ∧ i ≠ a ∧ i ≠ b := by
        simp [rem]
      have hc : ∀ i ∈ rem, P.mate i ∈ rem := by
        intro i hi
        obtain ⟨hir, hia, hib⟩ := (hrem i).mp hi
        have hma : P.mate i ≠ a := by
          intro h
          apply hib
          calc
            i = P.mate (P.mate i) := (P.involution i).symm
            _ = b := congrArg P.mate h
        have hmb : P.mate i ≠ b := by
          intro h
          apply hia
          calc
            i = P.mate (P.mate i) := (P.involution i).symm
            _ = P.mate b := congrArg P.mate h
            _ = a := P.involution a
        have hm := closed i (by simp [hir])
        exact (hrem _).mpr ⟨by simpa [hma] using hm, hma, hmb⟩
      have hl : rem.length ≤ fuel := by
        have hh : rem.length ≤ rest.length := List.length_filter_le ..
        simp at hlen
        omega
      obtain ⟨ps, hps, hm, hcov⟩ := ih rem hl hc
      let p := (a,b,P.reverseEnds a)
      refine ⟨p :: ps, ?_, ?_, ?_⟩
      · simp only [pairLists, List.mem_flatMap, List.mem_map]
        refine ⟨b, hb, P.reverseEnds a, ?_, ps, hps, rfl⟩
        cases P.reverseEnds a <;> simp
      · intro q hq
        rcases List.mem_cons.mp hq with hq | hq
        · subst q
          exact ⟨rfl,rfl⟩
        · exact hm q hq
      · intro i hi
        by_cases hia : i = a
        · exact ⟨p, by simp, Or.inl hia.symm⟩
        by_cases hib : i = b
        · exact ⟨p, by simp, Or.inr hib.symm⟩
        have hir : i ∈ rest := by simpa [hia] using hi
        obtain ⟨q, hq, hqi⟩ := hcov i ((hrem i).mpr ⟨hir,hia,hib⟩)
        exact ⟨q, by simp [hq], hqi⟩

/-- Demand row sums, using exactly the shared normalization in Finite.lean. -/
def dualU (M : Model) (y : Fin M.rows → ℤ) : ℤ :=
  ∑ r : Fin M.rows, if r.val < 3 then y r else 0

def dualV (M : Model) (y : Fin M.rows → ℤ) : ℤ :=
  ∑ r : Fin M.rows, if 3 ≤ r.val ∧ r.val < 7 then y r else 0

theorem demand_split (M : Model) (y : Fin M.rows → ℤ) :
    DualDemand y = (dualU M y : ℝ) * UnitSquareSide + (dualV M y : ℝ) := by
  classical
  unfold DualDemand dualU dualV
  push_cast
  rw [Finset.sum_mul, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro r _
  by_cases h : r.val < 3
  · have h' : ¬3 ≤ r.val := by omega
    simp [demand,h,h']
  · by_cases h7 : r.val < 7
    · have h3 : 3 ≤ r.val := by omega
      simp [demand,h,h7,h3]
    · simp [demand,h,h7]

/-- Signed row pairs contain all the information used by a metric dual.
Repeated columns do not matter, and both endpoint orders are harmless. -/
abbrev ColumnType (M : Model) := (Fin M.rows × ℤ) × (Fin M.rows × ℤ)

def columnType (M : Model) (P : Pairing M) (wf : M.WellFormed)
    (i : Fin M.leaves.length) : ColumnType M :=
  ((rowIndex M wf i, (leafAt M i).sign),
    (rowIndex M wf (P.mate i), (leafAt M (P.mate i)).sign))

def evalColumn (M : Model) (y : Fin M.rows → ℤ) (c : ColumnType M) : ℤ :=
  c.1.2 * y c.1.1 + c.2.2 * y c.2.1

def columnSupport (M : Model) (P : Pairing M) (wf : M.WellFormed) :
    List (ColumnType M) :=
  List.ofFn (columnType M P wf)

/-- A certificate is checked against actual signed row types, never a hash.
The memoized list may deduplicate/reorder, provided its membership is exact. -/
def checkSupport (M : Model) (y : Fin M.rows → ℤ) (S : List (ColumnType M)) : Bool :=
  (List.ofFn y).all (fun z => decide (-1 ≤ z ∧ z ≤ 1)) &&
  S.all (fun c => decide (0 ≤ evalColumn M y c)) &&
  demandReject (dualU M y) (dualV M y)
    (S.any (fun c => decide (0 < evalColumn M y c)))

def checkDual (M : Model) (P : Pairing M) (wf : M.WellFormed)
    (y : Fin M.rows → ℤ) : Bool :=
  checkSupport M y (columnSupport M P wf)

theorem checkSupport_sound (M : Model) (P : Pairing M) (wf : M.WellFormed)
    (y : Fin M.rows → ℤ) (S : List (ColumnType M))
    (hS : ∀ c, c ∈ S ↔ c ∈ columnSupport M P wf)
    (h : checkSupport M y S = true) : DualCertificate P y := by
  simp only [checkSupport, Bool.and_eq_true] at h
  have hT : (List.ofFn y).all (fun z => decide (-1 ≤ z ∧ z ≤ 1)) = true := by tauto
  have hC : S.all (fun c => decide (0 ≤ evalColumn M y c)) = true := by tauto
  have hD : demandReject (dualU M y) (dualV M y)
      (S.any (fun c => decide (0 < evalColumn M y c))) = true := by tauto
  have hmem (i : Fin M.leaves.length) : columnType M P wf i ∈ S :=
    (hS _).mpr (List.mem_ofFn.mpr ⟨i,rfl⟩)
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro r
    have hh := List.all_eq_true.mp hT (y r) (List.mem_ofFn.mpr ⟨r,rfl⟩)
    exact of_decide_eq_true hh
  · intro i a b ha hb
    have hh := of_decide_eq_true (List.all_eq_true.mp hC _ (hmem i))
    have ha' : rowIndex M wf i = a := Fin.ext ha
    have hb' : rowIndex M wf (P.mate i) = b := Fin.ext hb
    simpa [evalColumn, columnType, ha', hb'] using hh
  · have hh := demandReject_sound _ _ _ hD
    rw [← demand_split M y] at hh
    rcases hh with hn | ⟨hz,hp⟩
    · exact Or.inl hn
    · right
      refine ⟨hz,?_⟩
      obtain ⟨c,hc,hp⟩ := List.any_eq_true.mp hp
      have hc' : c ∈ columnSupport M P wf := (hS c).mp hc
      obtain ⟨i,hi⟩ := List.mem_ofFn.mp hc'
      have hi' : 0 < evalColumn M y (columnType M P wf i) := by
        rw [hi]
        exact of_decide_eq_true hp
      exact ⟨i, rowIndex M wf i, rowIndex M wf (P.mate i), rfl, rfl, hi'⟩

theorem checkDual_sound (M : Model) (P : Pairing M) (wf : M.WellFormed)
    (y : Fin M.rows → ℤ) (h : checkDual M P wf y = true) :
    ¬ PositiveMetric P :=
  dualSound M P y wf (checkSupport_sound M P wf y _ (fun _ => Iff.rfl) h)

/-- Tests exercise the sign comparison through kernel reduction. -/
theorem demandReject_negative_test : demandReject (-1) 1 false = true := by decide
theorem demandReject_zero_test : demandReject 0 0 true = true := by decide
theorem demandReject_zero_no_strict_test : demandReject 0 0 false = false := by decide
theorem demandReject_positive_test : demandReject 1 (-1) true = false := by decide

/-- Subsets represented by sublists, keeping the original order. -/
def sublists {α : Type} : List α → List (List α)
  | [] => [[]]
  | a :: rest =>
    let ss := sublists rest
    ss ++ ss.map (fun s => a :: s)

theorem filter_mem_sublists {α : Type} (xs : List α) (p : α → Bool) :
    xs.filter p ∈ sublists xs := by
  induction xs with
  | nil => simp [sublists]
  | cons a rest ih =>
    cases h : p a with
    | false =>
      simp only [List.filter_cons, h, Bool.false_eq_true, if_false, sublists, List.mem_append]
      exact Or.inl ih
    | true =>
      simp only [List.filter_cons, h, if_true, sublists, List.mem_append, List.mem_map]
      exact Or.inr ⟨rest.filter p, ih, rfl⟩

/-- Pivot-subset partition recursion with arbitrary necessary block and
cross-block tests. Prior blocks are stored only for the latter test. -/
def partitionLists {α : Type} [DecidableEq α]
    (good : List α → Bool) (cross : List α → List α → Bool) :
    ℕ → List α → List (List α) → List (List (List α))
  | 0, xs, _ => if xs.isEmpty then [[]] else []
  | _+1, [], _ => [[]]
  | fuel+1, a :: rest, prev =>
    (sublists rest).flatMap (fun s =>
      let block := a :: s
      if good block && prev.all (cross block) then
        (partitionLists good cross fuel
          (rest.filter (fun x => decide (x ∉ block))) (block :: prev)).map
            (fun ps => block :: ps)
      else [])

/-- A block represented as a complete fiber of a label function. -/
def IsFiber {α β : Type} (all : List α) (f : α → β)
    (a : α) (block : List α) : Prop :=
  ∀ x, x ∈ block ↔ x ∈ all ∧ f x = f a

/-- Completeness of partition traversal, including arbitrary necessary
block and cross-block pruning. No labeling canonicalization is assumed. -/
theorem partitionLists_complete {α β : Type} [DecidableEq α] [DecidableEq β]
    (all : List α) (f : α → β)
    (good : List α → Bool) (cross : List α → List α → Bool)
    (hg : ∀ a ∈ all, ∀ B, IsFiber all f a B → good B = true)
    (hc : ∀ a ∈ all, ∀ b ∈ all, f a ≠ f b →
      ∀ A B, IsFiber all f a A → IsFiber all f b B → cross A B = true)
    (fuel : ℕ) (xs : List α) (prev : List (List α))
    (hlen : xs.length ≤ fuel)
    (hsub : ∀ x ∈ xs, x ∈ all)
    (hclosed : ∀ x ∈ xs, ∀ y ∈ all, f y = f x → y ∈ xs)
    (hprev : ∀ B ∈ prev, ∃ b ∈ all, b ∉ xs ∧ IsFiber all f b B) :
    ∃ ps ∈ partitionLists good cross fuel xs prev,
      (∀ B ∈ ps, ∃ a ∈ xs, IsFiber all f a B) ∧
      (∀ a ∈ xs, ∃ B ∈ ps, a ∈ B) := by
  induction fuel generalizing xs prev with
  | zero =>
    cases xs with
    | nil => exact ⟨[], by simp [partitionLists], by simp, by simp⟩
    | cons a rest => simp at hlen
  | succ fuel ih =>
    cases xs with
    | nil => exact ⟨[], by simp [partitionLists], by simp, by simp⟩
    | cons a rest =>
      let tail := rest.filter (fun x => decide (f x = f a))
      let B := a :: tail
      have ha : a ∈ all := hsub a (by simp)
      have hB : IsFiber all f a B := by
        intro x
        change x ∈ a :: tail ↔ x ∈ all ∧ f x = f a
        simp only [tail, List.mem_cons, List.mem_filter, decide_eq_true_eq]
        constructor
        · rintro (rfl | ⟨hr,he⟩)
          · exact ⟨ha,rfl⟩
          · exact ⟨hsub x (by simp [hr]),he⟩
        · rintro ⟨hx,he⟩
          have hr := hclosed a (by simp) x hx he
          rcases List.mem_cons.mp hr with h | h
          · exact Or.inl h
          · exact Or.inr ⟨h,he⟩
      let rem := rest.filter (fun x => decide (x ∉ B))
      have hrem (x : α) : x ∈ rem ↔ x ∈ a :: rest ∧ f x ≠ f a := by
        simp only [rem, List.mem_filter, decide_eq_true_eq, hB x, List.mem_cons]
        constructor
        · rintro ⟨hr,hn⟩
          exact ⟨Or.inr hr, fun he => hn ⟨hsub x (by simp [hr]),he⟩⟩
        · rintro ⟨hr,hn⟩
          refine ⟨?_, fun h => hn h.2⟩
          rcases hr with h | h
          · subst x
            exact (hn rfl).elim
          · exact h
      have hgB := hg a ha B hB
      have hcB : prev.all (cross B) = true := by
        apply List.all_eq_true.mpr
        intro A hA
        obtain ⟨b,hb,hnot,hfiber⟩ := hprev A hA
        have hne : f a ≠ f b := by
          intro h
          exact hnot (hclosed a (by simp) b hb h.symm)
        exact hc a ha b hb hne B A hB hfiber
      have hl : rem.length ≤ fuel := by
        have hh : rem.length ≤ rest.length := List.length_filter_le ..
        simp at hlen
        omega
      have hs : ∀ x ∈ rem, x ∈ all := fun x hx => hsub x ((hrem x).mp hx).1
      have hcl : ∀ x ∈ rem, ∀ y ∈ all, f y = f x → y ∈ rem := by
        intro x hx y hy he
        obtain ⟨hx',hn⟩ := (hrem x).mp hx
        exact (hrem y).mpr ⟨hclosed x hx' y hy he, fun h => hn (he.symm.trans h)⟩
      have hpr : ∀ A ∈ B :: prev, ∃ b ∈ all, b ∉ rem ∧ IsFiber all f b A := by
        intro A hA
        rcases List.mem_cons.mp hA with rfl | hA
        · exact ⟨a,ha,fun h => ((hrem a).mp h).2 rfl,hB⟩
        · obtain ⟨b,hb,hnot,hfiber⟩ := hprev A hA
          exact ⟨b,hb,fun h => hnot ((hrem b).mp h).1,hfiber⟩
      obtain ⟨ps,hps,hfib,hcov⟩ := ih rem (B :: prev) hl hs hcl hpr
      refine ⟨B :: ps, ?_, ?_, ?_⟩
      · simp only [partitionLists, List.mem_flatMap]
        refine ⟨tail,filter_mem_sublists rest _,?_⟩
        change B :: ps ∈
          (if good B && prev.all (cross B) then
            (partitionLists good cross fuel rem (B :: prev)).map
              (fun qs => B :: qs)
          else [])
        simp only [hgB,hcB,Bool.and_self,if_true,List.mem_map]
        exact ⟨ps,hps,rfl⟩
      · intro A hA
        rcases List.mem_cons.mp hA with rfl | hA
        · exact ⟨a,by simp,hB⟩
        · obtain ⟨b,hb,hfiber⟩ := hfib A hA
          exact ⟨b,((hrem b).mp hb).1,hfiber⟩
      · intro x hx
        by_cases he : f x = f a
        · exact ⟨B,by simp,(hB x).mpr ⟨hsub x hx,he⟩⟩
        · obtain ⟨A,hA,hxA⟩ := hcov x ((hrem x).mpr ⟨hx,he⟩)
          exact ⟨A,by simp [hA],hxA⟩

/-- Finite sets for charge/excess: repetitions in an input representation
cannot alter the mathematical block. -/
def blockCharge (M : Model) (B : List (Fin M.degrees.length)) : ℤ :=
  ∑ i ∈ B.toFinset, M.charges[i.val]!

def blockExcess (M : Model) (B : List (Fin M.degrees.length)) : ℤ :=
  ∑ i ∈ B.toFinset, ((M.degrees.get i : ℤ) - 2)

def blockRank (M : Model) (B : List (Fin M.degrees.length)) : ℤ :=
  2 + blockExcess M B / 2

def blockHas {n : ℕ} (B : List (Fin n)) (v : ℕ) : Bool :=
  B.any (fun i => i.val == v)

def blockBetween (M : Model) (A B : List (Fin M.degrees.length)) : ℕ :=
  (M.leaves.filter (fun e =>
    (blockHas A e.start && blockHas B e.finish) ||
    (blockHas A e.finish && blockHas B e.start))).length

theorem fiber_finset (M : Model) (C : Cover M) (a : Fin M.degrees.length)
    (B : List (Fin M.degrees.length))
    (hB : IsFiber (List.finRange M.degrees.length) C.block a B) :
    B.toFinset = Finset.univ.filter (fun i => C.block i = C.block a) := by
  ext i
  simp [hB i]

theorem fiber_charge (M : Model) (C : Cover M) (a : Fin M.degrees.length)
    (B : List (Fin M.degrees.length))
    (hB : IsFiber (List.finRange M.degrees.length) C.block a B) :
    blockCharge M B = C.charge (C.block a).val := by
  classical
  unfold blockCharge Cover.charge
  rw [fiber_finset M C a B hB, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro i _
  simp only [Fin.ext_iff]

theorem fiber_excess (M : Model) (C : Cover M) (a : Fin M.degrees.length)
    (B : List (Fin M.degrees.length))
    (hB : IsFiber (List.finRange M.degrees.length) C.block a B) :
    blockExcess M B = C.excess (C.block a).val := by
  classical
  unfold blockExcess Cover.excess
  rw [fiber_finset M C a B hB, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro i _
  simp only [Fin.ext_iff]

theorem fiber_has (M : Model) (C : Cover M) (a : Fin M.degrees.length)
    (B : List (Fin M.degrees.length))
    (hB : IsFiber (List.finRange M.degrees.length) C.block a B)
    (v : ℕ) (hv : v < M.degrees.length) :
    blockHas B v = true ↔ C.blockAt v = (C.block a).val := by
  let i : Fin M.degrees.length := ⟨v,hv⟩
  have hm : blockHas B v = true ↔ i ∈ B := by
    simp only [blockHas,List.any_eq_true,beq_iff_eq]
    constructor
    · rintro ⟨j,hj,h⟩
      have hji : j = i := Fin.ext h
      exact hji ▸ hj
    · intro hi
      exact ⟨i,hi,rfl⟩
  rw [hm,hB i]
  simp [Cover.blockAt,hv,i,Fin.ext_iff]

theorem bool_eq_of_true_iff (x y : Bool) (h : x = true ↔ y = true) : x = y := by
  cases x <;> cases y <;> simp_all

theorem filter_eq_on {α : Type} (xs : List α) (p q : α → Bool)
    (h : ∀ x ∈ xs, p x = q x) : xs.filter p = xs.filter q := by
  induction xs with
  | nil => rfl
  | cons a rest ih =>
    have ha := h a (by simp)
    have hr := ih (fun x hx => h x (by simp [hx]))
    rw [List.filter_cons,List.filter_cons,ha,hr]

theorem fiber_between (M : Model) (C : Cover M) (wf : M.WellFormed)
    (a b : Fin M.degrees.length) (A B : List (Fin M.degrees.length))
    (hA : IsFiber (List.finRange M.degrees.length) C.block a A)
    (hB : IsFiber (List.finRange M.degrees.length) C.block b B) :
    blockBetween M A B = C.betweenCount (C.block a).val (C.block b).val := by
  unfold blockBetween Cover.betweenCount
  congr 1
  apply filter_eq_on
  intro e he
  have hv := wf.2.2.2 e he
  have h (c : Fin M.degrees.length) (D : List (Fin M.degrees.length))
      (hD : IsFiber (List.finRange M.degrees.length) C.block c D)
      (v : ℕ) (hval : v < M.degrees.length) :
      blockHas D v = (C.blockAt v == (C.block c).val) := by
    apply bool_eq_of_true_iff
    simpa only [beq_iff_eq] using fiber_has M C c D hD v hval
  rw [h a A hA e.start hv.1,h a A hA e.finish hv.2.1,
      h b B hB e.start hv.1,h b B hB e.finish hv.2.1]
  rw [Bool.and_comm (C.blockAt e.finish == (C.block a).val)]

def blockGood (M : Model) (B : List (Fin M.degrees.length)) : Bool :=
  decide (blockCharge M B = 0 ∧ -2 ≤ blockExcess M B ∧
    blockExcess M B % 2 = 0 ∧ blockBetween M B B % 2 = 0)

def blocksCompatible (M : Model) (A B : List (Fin M.degrees.length)) : Bool :=
  decide (blockBetween M A B % 2 = 0)

theorem blockGood_of_admissible (M : Model) (C : Cover M) (P : Pairing M)
    (ha : Admissible M C P) (a : Fin M.degrees.length)
    (B : List (Fin M.degrees.length))
    (hB : IsFiber (List.finRange M.degrees.length) C.block a B) :
    blockGood M B = true := by
  have ho : C.occupied (C.block a).val := ⟨a,rfl⟩
  obtain ⟨hc,he,hp⟩ := ha.2.1 _ ho
  have hb := ha.2.2.1 _ _ ho ho
  unfold blockGood
  apply decide_eq_true
  rw [fiber_charge M C a B hB,fiber_excess M C a B hB,
    fiber_between M C ha.1 a a B B hB hB]
  exact ⟨hc,he,hp,hb⟩

theorem blocksCompatible_of_admissible (M : Model) (C : Cover M) (P : Pairing M)
    (ha : Admissible M C P) (a b : Fin M.degrees.length)
    (A B : List (Fin M.degrees.length))
    (hA : IsFiber (List.finRange M.degrees.length) C.block a A)
    (hB : IsFiber (List.finRange M.degrees.length) C.block b B) :
    blocksCompatible M A B = true := by
  unfold blocksCompatible
  apply decide_eq_true
  rw [fiber_between M C ha.1 a b A B hA hB]
  exact ha.2.2.1 _ _ ⟨a,rfl⟩ ⟨b,rfl⟩

def modelPartitions (M : Model) : List (List (List (Fin M.degrees.length))) :=
  partitionLists (blockGood M) (blocksCompatible M) M.degrees.length
    (List.finRange M.degrees.length) []

/-- Every shared admissible cover has a partition in the pruned search.
Fiber equality is the precise connection between arbitrary cover labels and
the unlabeled partition; no geometric site identification is performed. -/
theorem modelPartitions_complete (M : Model) (C : Cover M) (P : Pairing M)
    (ha : Admissible M C P) :
    ∃ ps ∈ modelPartitions M,
      (∀ B ∈ ps, ∃ a, IsFiber (List.finRange M.degrees.length) C.block a B) ∧
      (∀ a : Fin M.degrees.length, ∃ B ∈ ps, a ∈ B) := by
  obtain ⟨ps,hps,hf,hcov⟩ := partitionLists_complete
    (List.finRange M.degrees.length) C.block (blockGood M) (blocksCompatible M)
    (fun a _ B hB => blockGood_of_admissible M C P ha a B hB)
    (fun a _ b _ _ A B hA hB => blocksCompatible_of_admissible M C P ha a b A B hA hB)
    M.degrees.length (List.finRange M.degrees.length) []
    (by simp) (by simp) (by simp) (by simp)
  exact ⟨ps,hps,fun B hB => by
    obtain ⟨a,_,h⟩ := hf B hB
    exact ⟨a,h⟩,fun a => hcov a (by simp)⟩

/-- Positive-rank touched block, required by the shared admissibility contract. -/
def touchesBlock (M : Model) (B : List (Fin M.degrees.length)) : Bool :=
  M.leaves.any (fun e => blockHas B e.start || blockHas B e.finish)

def partitionPositive (M : Model) (ps : List (List (Fin M.degrees.length))) : Bool :=
  ps.any (fun B => decide (1 < blockRank M B) && touchesBlock M B)

theorem fiber_rank (M : Model) (C : Cover M) (a : Fin M.degrees.length)
    (B : List (Fin M.degrees.length))
    (hB : IsFiber (List.finRange M.degrees.length) C.block a B) :
    blockRank M B = C.h (C.block a).val := by
  unfold blockRank Cover.h
  rw [fiber_excess M C a B hB]

theorem partitionPositive_of_admissible (M : Model) (C : Cover M) (P : Pairing M)
    (ha : Admissible M C P) (ps : List (List (Fin M.degrees.length)))
    (hfib : ∀ B ∈ ps, ∃ a, IsFiber (List.finRange M.degrees.length) C.block a B)
    (hcov : ∀ a : Fin M.degrees.length, ∃ B ∈ ps, a ∈ B) :
    partitionPositive M ps = true := by
  obtain ⟨v,⟨e,he,hv⟩,hr⟩ := ha.2.2.2.1
  have hval := ha.1.2.2.2 e he
  have hvl : v < M.degrees.length := by
    rcases hv with h | h <;> omega
  let i : Fin M.degrees.length := ⟨v,hvl⟩
  obtain ⟨B,hB,hi⟩ := hcov i
  obtain ⟨a,hf⟩ := hfib B hB
  have hhas : blockHas B v = true := List.any_eq_true.mpr ⟨i,hi,beq_iff_eq.mpr rfl⟩
  have hl := (fiber_has M C a B hf v hvl).mp hhas
  have hr' : 1 < blockRank M B := by
    rw [fiber_rank M C a B hf, ← hl]
    exact hr
  apply List.any_eq_true.mpr
  refine ⟨B,hB,?_⟩
  simp only [Bool.and_eq_true]
  refine ⟨decide_eq_true hr',?_⟩
  apply List.any_eq_true.mpr
  refine ⟨e,he,?_⟩
  rcases hv with h | h
  · rw [h,hhas]
    rfl
  · rw [h,hhas]
    simp

/-- Exact endpoint and rank-one tests against the enumerated partition. -/
def allowedPair (M : Model) (ps : List (List (Fin M.degrees.length)))
    (i j : Fin M.leaves.length) (rev : Bool) : Bool :=
  [false,true].all (fun bit =>
    let v := (leafAt M i).slot bit
    let w := (leafAt M j).slot (if rev then !bit else bit)
    ps.any (fun B => blockHas B v && blockHas B w &&
      decide (blockRank M B ≠ 1 ∨ v ≠ w)))

theorem slot_bound (M : Model) (wf : M.WellFormed)
    (i : Fin M.leaves.length) (bit : Bool) :
    (leafAt M i).slot bit < M.degrees.length := by
  have h := wf.2.2.2 (leafAt M i) (List.get_mem M.leaves i)
  cases bit
  · exact h.1
  · exact h.2.1

theorem allowedPair_of_admissible (M : Model) (C : Cover M) (P : Pairing M)
    (ha : Admissible M C P) (ps : List (List (Fin M.degrees.length)))
    (hfib : ∀ B ∈ ps, ∃ a, IsFiber (List.finRange M.degrees.length) C.block a B)
    (hcov : ∀ a : Fin M.degrees.length, ∃ B ∈ ps, a ∈ B)
    (i : Fin M.leaves.length) :
    allowedPair M ps i (P.mate i) (P.reverseEnds i) = true := by
  apply List.all_eq_true.mpr
  intro bit _
  let v := (leafAt M i).slot bit
  let w := P.partnerSite i bit
  have hv : v < M.degrees.length := slot_bound M ha.1 i bit
  have hw : w < M.degrees.length :=
    slot_bound M ha.1 (P.mate i) (if P.reverseEnds i then !bit else bit)
  let vi : Fin M.degrees.length := ⟨v,hv⟩
  obtain ⟨B,hB,hvi⟩ := hcov vi
  obtain ⟨a,hf⟩ := hfib B hB
  have ha' : blockHas B v = true := List.any_eq_true.mpr ⟨vi,hvi,beq_iff_eq.mpr rfl⟩
  have hl := (fiber_has M C a B hf v hv).mp ha'
  have he : C.blockAt v = C.blockAt w ∧
      (C.h (C.blockAt v) = 1 → v ≠ w) := ha.2.2.2.2.1 i bit
  have hb' : blockHas B w = true :=
    (fiber_has M C a B hf w hw).mpr (he.1.symm.trans hl)
  have hr : blockRank M B = C.h (C.blockAt v) := by
    rw [fiber_rank M C a B hf,← hl]
  have htest : blockRank M B ≠ 1 ∨ v ≠ w := by
    by_cases h : blockRank M B = 1
    · exact Or.inr (he.2 (hr.symm.trans h))
    · exact Or.inl h
  change ps.any (fun B => blockHas B v && blockHas B w &&
    decide (blockRank M B ≠ 1 ∨ v ≠ w)) = true
  apply List.any_eq_true.mpr
  exact ⟨B,hB,by simp [ha',hb',htest]⟩

abbrev PairCode (M : Model) := Fin M.leaves.length × Fin M.leaves.length × Bool

def Matches (M : Model) (P : Pairing M) (ps : List (PairCode M)) : Prop :=
  ∀ p ∈ ps, P.mate p.1 = p.2.1 ∧ P.reverseEnds p.1 = p.2.2

def Encodes (M : Model) (P : Pairing M) (ps : List (PairCode M)) : Prop :=
  Matches M P ps ∧ ∀ i, ∃ p ∈ ps, p.1 = i ∨ p.2.1 = i

/-- Streaming traversal: only the prefix is kept; the two Boolean callbacks
may reject a candidate or discharge an entire branch. -/
def pairCheck {α : Type} [DecidableEq α]
    (allowed : α → α → Bool → Bool)
    (early finish : List (α × α × Bool) → Bool) :
    ℕ → List α → List (α × α × Bool) → Bool
  | 0, xs, pref => early pref || (xs.isEmpty && finish pref)
  | _+1, [], pref => early pref || finish pref
  | fuel+1, a :: rest, pref =>
    early pref || rest.all (fun b => [false,true].all (fun rev =>
      if allowed a b rev then
        pairCheck allowed early finish fuel
          (rest.filter (fun i => i != a && i != b)) ((a,b,rev) :: pref)
      else true))

/-- Completeness of the streaming search with endpoint filtering and arbitrary
proved early and terminal tests. The proof follows the actual involution. -/
theorem pairCheck_sound (M : Model) (P : Pairing M)
    (allowed : Fin M.leaves.length → Fin M.leaves.length → Bool → Bool)
    (early finish : List (PairCode M) → Bool) (Goal : Prop)
    (hallow : ∀ i, allowed i (P.mate i) (P.reverseEnds i) = true)
    (hearly : ∀ ps, Matches M P ps → early ps = true → Goal)
    (hfinish : ∀ ps, Encodes M P ps → finish ps = true → Goal)
    (fuel : ℕ) (xs : List (Fin M.leaves.length)) (pref : List (PairCode M))
    (hlen : xs.length ≤ fuel)
    (hclosed : ∀ i ∈ xs, P.mate i ∈ xs)
    (hmatch : Matches M P pref)
    (hcov : ∀ i, i ∈ xs ∨ ∃ p ∈ pref, p.1 = i ∨ p.2.1 = i)
    (hcheck : pairCheck allowed early finish fuel xs pref = true) : Goal := by
  induction fuel generalizing xs pref with
  | zero =>
    cases xs with
    | cons a rest => simp at hlen
    | nil =>
      have h : early pref = true ∨ finish pref = true := by
        simpa [pairCheck] using hcheck
      rcases h with h | h
      · exact hearly pref hmatch h
      · exact hfinish pref ⟨hmatch,fun i => by simpa using hcov i⟩ h
  | succ fuel ih =>
    cases xs with
    | nil =>
      have h : early pref = true ∨ finish pref = true := by
        simpa [pairCheck] using hcheck
      rcases h with h | h
      · exact hearly pref hmatch h
      · exact hfinish pref ⟨hmatch,fun i => by simpa using hcov i⟩ h
    | cons a rest =>
      simp only [pairCheck,Bool.or_eq_true] at hcheck
      rcases hcheck with h | h
      · exact hearly pref hmatch h
      · let b := P.mate a
        have hb : b ∈ rest := by
          have hb' := hclosed a (by simp)
          simpa [b,P.noFixed] using hb'
        let rem := rest.filter (fun i => i != a && i != b)
        let p : PairCode M := (a,b,P.reverseEnds a)
        have hrem (i : Fin M.leaves.length) :
            i ∈ rem ↔ i ∈ rest ∧ i ≠ a ∧ i ≠ b := by simp [rem]
        have hc : ∀ i ∈ rem, P.mate i ∈ rem := by
          intro i hi
          obtain ⟨hir,hia,hib⟩ := (hrem i).mp hi
          have hma : P.mate i ≠ a := by
            intro he
            apply hib
            calc
              i = P.mate (P.mate i) := (P.involution i).symm
              _ = b := congrArg P.mate he
          have hmb : P.mate i ≠ b := by
            intro he
            apply hia
            calc
              i = P.mate (P.mate i) := (P.involution i).symm
              _ = P.mate b := congrArg P.mate he
              _ = a := P.involution a
          have hm := hclosed i (by simp [hir])
          exact (hrem _).mpr ⟨by simpa [hma] using hm,hma,hmb⟩
        have hl : rem.length ≤ fuel := by
          have hh : rem.length ≤ rest.length := List.length_filter_le ..
          simp at hlen
          omega
        have hm : Matches M P (p :: pref) := by
          intro q hq
          rcases List.mem_cons.mp hq with rfl | hq
          · exact ⟨rfl,rfl⟩
          · exact hmatch q hq
        have hv : ∀ i, i ∈ rem ∨ ∃ q ∈ p :: pref, q.1 = i ∨ q.2.1 = i := by
          intro i
          rcases hcov i with hi | ⟨q,hq,hqi⟩
          · by_cases hia : i = a
            · exact Or.inr ⟨p,by simp,Or.inl hia.symm⟩
            by_cases hib : i = b
            · exact Or.inr ⟨p,by simp,Or.inr hib.symm⟩
            have hir : i ∈ rest := by simpa [hia] using hi
            exact Or.inl ((hrem i).mpr ⟨hir,hia,hib⟩)
          · exact Or.inr ⟨q,by simp [hq],hqi⟩
        have hchosen := List.all_eq_true.mp h b hb
        have hbit : P.reverseEnds a ∈ [false,true] := by
          cases P.reverseEnds a <;> simp
        have hnext := List.all_eq_true.mp hchosen (P.reverseEnds a) hbit
        have hal : allowed a b (P.reverseEnds a) = true := hallow a
        rw [if_pos hal] at hnext
        exact ih rem (p :: pref) hl hc hm hv hnext

/-- Edges of the partial group graph, derived from chosen mate pairs. -/
def groupEdges (M : Model) (ps : List (PairCode M)) : List (ℕ × ℕ) :=
  ps.map (fun p => ((leafAt M p.1).group, (leafAt M p.2.1).group))

def halfCheck (M : Model) (ps : List (PairCode M)) : Bool :=
  ps.any (fun p => decide ((leafAt M p.1).group = 0 ∧
    (leafAt M p.2.1).group = 0 ∧
    (leafAt M p.1).row = (leafAt M p.2.1).row ∧ p.2.2 = true))

def anchorCheck (M : Model) (ps : List (PairCode M)) : Bool :=
  ps.any (fun p => decide ((leafAt M p.1).group < 2 ∧
    (leafAt M p.1).group = (leafAt M p.2.1).group ∧ p.2.2 = false))

/-- Finite reachability expansion. Deduplication is unnecessary for soundness. -/
def reachStep (es : List (ℕ × ℕ)) (seen : List ℕ) : List ℕ :=
  seen ++ es.flatMap (fun e =>
    (if e.1 ∈ seen then [e.2] else []) ++
    (if e.2 ∈ seen then [e.1] else []))

def reached (es : List (ℕ × ℕ)) (root : ℕ) : ℕ → List ℕ
  | 0 => [root]
  | n+1 => reachStep es (reached es root n)

theorem reached_sound (R : ℕ → ℕ → Prop)
    (sym : ∀ a b, R a b → R b a) (es : List (ℕ × ℕ))
    (hes : ∀ e ∈ es, R e.1 e.2) (root : ℕ) (fuel : ℕ)
    (v : ℕ) (hv : v ∈ reached es root fuel) : Relation.ReflTransGen R root v := by
  induction fuel generalizing v with
  | zero =>
    have hv' : v = root := by simpa [reached] using hv
    subst v
    exact Relation.ReflTransGen.refl
  | succ fuel ih =>
    simp only [reached,reachStep,List.mem_append,List.mem_flatMap] at hv
    rcases hv with hv | ⟨e,he,hv⟩
    · exact ih v hv
    · rcases hv with hv | hv
      · by_cases h : e.1 ∈ reached es root fuel
        · have hv' : v = e.2 := by simpa [h] using hv
          subst v
          exact (ih e.1 h).tail (hes e he)
        · simp [h] at hv
      · by_cases h : e.2 ∈ reached es root fuel
        · have hv' : v = e.1 := by simpa [h] using hv
          subst v
          exact (ih e.2 h).tail (sym _ _ (hes e he))
        · simp [h] at hv

theorem reach_symm (R : ℕ → ℕ → Prop)
    (sym : ∀ a b, R a b → R b a) {a b : ℕ}
    (h : Relation.ReflTransGen R a b) : Relation.ReflTransGen R b a := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hs ih => exact (Relation.ReflTransGen.single (sym _ _ hs)).trans ih

theorem groupEdge_symm (M : Model) (P : Pairing M) (a b : ℕ) :
    GroupEdge P a b → GroupEdge P b a := by
  rintro ⟨i,ha,hb⟩
  exact ⟨P.mate i,hb,by simpa only [P.involution] using ha⟩

theorem groupEdges_sound (M : Model) (P : Pairing M) (ps : List (PairCode M))
    (hm : Matches M P ps) (e : ℕ × ℕ) (he : e ∈ groupEdges M ps) :
    GroupEdge P e.1 e.2 := by
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp he
  exact ⟨p.1,rfl,by rw [(hm p hp).1]⟩

def connectedCheck (M : Model) (ps : List (PairCode M)) : Bool :=
  (List.range M.groups).all (fun g =>
    decide (g ∈ reached (groupEdges M ps) 0 M.groups))

def eventsCheck (M : Model) (ps : List (PairCode M)) : Bool :=
  halfCheck M ps && anchorCheck M ps && connectedCheck M ps

/-- Established events are sound on a prefix, without any assumption about
the remaining pairs. This justifies pruning the entire branch. -/
theorem eventsCheck_sound (M : Model) (P : Pairing M) (ps : List (PairCode M))
    (hm : Matches M P ps) (h : eventsCheck M ps = true) : Events P := by
  simp only [eventsCheck,Bool.and_eq_true] at h
  have hh : halfCheck M ps = true := by tauto
  have ha : anchorCheck M ps = true := by tauto
  have hc : connectedCheck M ps = true := by tauto
  refine ⟨?_,?_,?_⟩
  · obtain ⟨p,hp,ht⟩ := List.any_eq_true.mp hh
    obtain ⟨h1,h2,h3,h4⟩ := of_decide_eq_true ht
    obtain ⟨hm1,hm2⟩ := hm p hp
    exact ⟨p.1,h1,by rw [hm1]; exact h2,by rw [hm1]; exact h3,hm2.trans h4⟩
  · obtain ⟨p,hp,ht⟩ := List.any_eq_true.mp ha
    obtain ⟨h1,h2,h3⟩ := of_decide_eq_true ht
    obtain ⟨hm1,hm2⟩ := hm p hp
    exact ⟨p.1,h1,by rw [hm1]; exact h2,hm2.trans h3⟩
  · intro a b ha hb
    have hreach (g : ℕ) (hg : g < M.groups) : Relation.ReflTransGen (GroupEdge P) 0 g := by
      have hg' := of_decide_eq_true (List.all_eq_true.mp hc g (List.mem_range.mpr hg))
      exact reached_sound (GroupEdge P) (groupEdge_symm M P) (groupEdges M ps)
        (groupEdges_sound M P ps hm) 0 M.groups g hg'
    exact (reach_symm (GroupEdge P) (groupEdge_symm M P) (hreach a ha)).trans (hreach b hb)

/-- Actual paired endpoint slots represented by an undirected list of edges. -/
def endpointPair (M : Model) (p : PairCode M) (bit : Bool) : ℕ × ℕ :=
  ((leafAt M p.1).slot bit,
    (leafAt M p.2.1).slot (if p.2.2 then !bit else bit))

def siteEdges (M : Model) (ps : List (PairCode M)) : List (ℕ × ℕ) :=
  ps.flatMap (fun p => [endpointPair M p false,endpointPair M p true])

theorem siteEdges_cover (M : Model) (P : Pairing M) (ps : List (PairCode M))
    (henc : Encodes M P ps) (i : Fin M.leaves.length) (bit : Bool) :
    ((leafAt M i).slot bit,P.partnerSite i bit) ∈ siteEdges M ps ∨
    (P.partnerSite i bit,(leafAt M i).slot bit) ∈ siteEdges M ps := by
  obtain ⟨p,hp,hi⟩ := henc.2 i
  obtain ⟨hm,hr⟩ := henc.1 p hp
  rcases hi with hi | hi
  · left
    apply List.mem_flatMap.mpr
    refine ⟨p,hp,?_⟩
    cases bit <;> simp [endpointPair,← hi,Pairing.partnerSite,hm,hr]
  · have hm' : P.mate p.2.1 = p.1 := by rw [← hm,P.involution]
    have hr' : P.reverseEnds p.2.1 = p.2.2 := by rw [← hm,P.symmetricBits,hr]
    right
    apply List.mem_flatMap.mpr
    refine ⟨p,hp,?_⟩
    cases h : p.2.2 <;> cases bit <;>
      simp [endpointPair,← hi,Pairing.partnerSite,hm',hr',h]

/-- A simple union labeling. Its outputs are checked, rather than trusting
the implementation of union-find or its representative choices. -/
def labelAt (labels : List ℕ) (v : ℕ) : ℕ := labels[v]!

def mergeLabels (labels : List ℕ) (a b : ℕ) : List ℕ :=
  labels.map (fun x => if x = labelAt labels b then labelAt labels a else x)

def labelsFor (n : ℕ) (es : List (ℕ × ℕ)) : List ℕ :=
  es.foldl (fun labels e => mergeLabels labels e.1 e.2) (List.range n)

def labelsPreserve (labels : List ℕ) (es : List (ℕ × ℕ)) : Bool :=
  es.all (fun e => labelAt labels e.1 == labelAt labels e.2)

theorem labelsPreserve_siteLink (M : Model) (P : Pairing M) (ps : List (PairCode M))
    (henc : Encodes M P ps) (labels : List ℕ)
    (h : labelsPreserve labels (siteEdges M ps) = true) :
    ∀ v w, SiteLink P v w → labelAt labels v = labelAt labels w := by
  intro v w hlink
  obtain ⟨i,bit,hv,hw⟩ := hlink
  rw [← hv,← hw]
  rcases siteEdges_cover M P ps henc i bit with he | he
  · exact beq_iff_eq.mp (List.all_eq_true.mp h _ he)
  · exact (beq_iff_eq.mp (List.all_eq_true.mp h _ he)).symm

theorem reach_preserves (R : ℕ → ℕ → Prop) (f : ℕ → ℕ)
    (h : ∀ a b, R a b → f a = f b) {a b : ℕ}
    (hab : Relation.ReflTransGen R a b) : f a = f b := by
  induction hab with
  | refl => rfl
  | tail _ hs ih => exact ih.trans (h _ _ hs)

def siteTouched (M : Model) (v : ℕ) : Bool :=
  M.leaves.any (fun e => e.start == v || e.finish == v)

theorem siteTouched_iff (M : Model) (v : ℕ) :
    siteTouched M v = true ↔ touched M v := by
  simp [siteTouched,touched,List.any_eq_true,Bool.or_eq_true]

def touchedSites (M : Model) (B : List (Fin M.degrees.length)) :
    Finset (Fin M.degrees.length) :=
  B.toFinset.filter (fun i => siteTouched M i.val = true)

def blockLabelCount (M : Model) (B : List (Fin M.degrees.length))
    (labels : List ℕ) : ℕ :=
  ((touchedSites M B).image (fun i => labelAt labels i.val)).card

/-- A separating label is constant along every actual link. Thus the
number of distinct labels in a touched block is no greater than its palette
bound; the label map need not compute exact connected components. -/
theorem blockLabelCount_le (M : Model) (C : Cover M) (P : Pairing M)
    (ha : Admissible M C P) (a : Fin M.degrees.length)
    (B : List (Fin M.degrees.length))
    (hB : IsFiber (List.finRange M.degrees.length) C.block a B)
    (labels : List ℕ)
    (hpres : ∀ v w, SiteLink P v w → labelAt labels v = labelAt labels w) :
    (blockLabelCount M B labels : ℤ) ≤ blockRank M B := by
  classical
  obtain ⟨pal,hpal,hconn⟩ := ha.2.2.2.2.2
  let S := touchedSites M B
  let R := blockRank M B
  have hs (i : Fin M.degrees.length) (hi : i ∈ S) :
      touched M i.val ∧ C.blockAt i.val = (C.block a).val := by
    have hm := Finset.mem_filter.mp hi
    have hb : i ∈ B := List.mem_toFinset.mp hm.1
    have hl := (hB i).mp hb
    exact ⟨(siteTouched_iff M i.val).mp hm.2,by
      simp [Cover.blockAt,i.isLt,hl.2]⟩
  have hpalbound (i : Fin M.degrees.length) (hi : i ∈ S) :
      (pal i.val : ℤ) < R := by
    have h := hpal i.val (hs i hi).1
    rw [(hs i hi).2] at h
    simpa only [R,fiber_rank M C a B hB] using h
  have hfactor (i j : Fin M.degrees.length) (hi : i ∈ S) (hj : j ∈ S)
      (h : pal i.val = pal j.val) : labelAt labels i.val = labelAt labels j.val := by
    have he := (hs i hi).2.trans (hs j hj).2.symm
    exact reach_preserves (SiteLink P) (labelAt labels) hpres
      ((hconn i.val j.val (hs i hi).1 (hs j hj).1 he).mp h)
  let f (v : ℕ) : ℕ :=
    if h : ∃ i ∈ S, pal i.val = v then labelAt labels (Classical.choose h).val else 0
  have hf (i : Fin M.degrees.length) (hi : i ∈ S) :
      f (pal i.val) = labelAt labels i.val := by
    have h : ∃ j ∈ S, pal j.val = pal i.val := ⟨i,hi,rfl⟩
    unfold f
    rw [dif_pos h]
    exact hfactor (Classical.choose h) i (Classical.choose_spec h).1 hi
      (Classical.choose_spec h).2
  have hsubset : S.image (fun i => labelAt labels i.val) ⊆
      (Finset.range R.toNat).image f := by
    intro x hx
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hx
    apply Finset.mem_image.mpr
    refine ⟨pal i.val,Finset.mem_range.mpr ?_,hf i hi⟩
    have hp := hpalbound i hi
    omega
  have hcard : (S.image (fun i => labelAt labels i.val)).card ≤ R.toNat := by
    have h := (Finset.card_le_card hsubset).trans
      (Finset.card_image_le (s := Finset.range R.toNat) (f := f))
    simpa only [Finset.card_range] using h
  have hR : 0 ≤ R := by
    have he := (ha.2.1 _ ⟨a,rfl⟩).2.1
    dsimp [R]
    rw [fiber_rank M C a B hB]
    unfold Cover.h
    omega
  change (↑(S.image (fun i => labelAt labels i.val)).card : ℤ) ≤ R
  omega

def paletteReject (M : Model) (blocks : List (List (Fin M.degrees.length)))
    (ps : List (PairCode M)) : Bool :=
  let es := siteEdges M ps
  let labels := labelsFor M.degrees.length es
  labelsPreserve labels es &&
    blocks.any (fun B => decide (blockRank M B < (blockLabelCount M B labels : ℤ)))

/-- Rejection at a complete matching is sound even if the labeling is
provided by an untrusted implementation, since all links are rechecked. -/
theorem paletteReject_sound (M : Model) (C : Cover M) (P : Pairing M)
    (ha : Admissible M C P) (blocks : List (List (Fin M.degrees.length)))
    (hfib : ∀ B ∈ blocks, ∃ a, IsFiber (List.finRange M.degrees.length) C.block a B)
    (ps : List (PairCode M)) (henc : Encodes M P ps)
    (h : paletteReject M blocks ps = true) : False := by
  let es := siteEdges M ps
  let labels := labelsFor M.degrees.length es
  change (labelsPreserve labels es && blocks.any
    (fun B => decide (blockRank M B < (blockLabelCount M B labels : ℤ)))) = true at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨hpres,hbad⟩ := h
  obtain ⟨B,hB,hlt⟩ := List.any_eq_true.mp hbad
  obtain ⟨a,hf⟩ := hfib B hB
  have hle := blockLabelCount_le M C P ha a B hf labels
    (labelsPreserve_siteLink M P ps henc labels hpres)
  exact (not_lt_of_ge hle) (of_decide_eq_true hlt)

/-- Both orders of each represented pair; equality of membership with the
actual column list is proved below. -/
def pairColumn (M : Model) (wf : M.WellFormed) (p : PairCode M) : ColumnType M :=
  ((rowIndex M wf p.1,(leafAt M p.1).sign),
    (rowIndex M wf p.2.1,(leafAt M p.2.1).sign))

def swapColumn {M : Model} (c : ColumnType M) : ColumnType M := (c.2,c.1)

def pairSupport (M : Model) (wf : M.WellFormed) (ps : List (PairCode M)) :
    List (ColumnType M) :=
  ps.flatMap (fun p => [pairColumn M wf p,swapColumn (M := M) (pairColumn M wf p)])

theorem pairColumn_eq (M : Model) (P : Pairing M) (wf : M.WellFormed)
    (p : PairCode M) (hm : P.mate p.1 = p.2.1) :
    pairColumn M wf p = columnType M P wf p.1 := by
  simp [pairColumn,columnType,hm]

theorem pairColumn_swap_eq (M : Model) (P : Pairing M) (wf : M.WellFormed)
    (p : PairCode M) (hm : P.mate p.1 = p.2.1) :
    swapColumn (M := M) (pairColumn M wf p) = columnType M P wf p.2.1 := by
  have hm' : P.mate p.2.1 = p.1 := by rw [← hm,P.involution]
  simp [swapColumn,pairColumn,columnType,hm']

theorem pairSupport_exact (M : Model) (P : Pairing M) (wf : M.WellFormed)
    (ps : List (PairCode M)) (henc : Encodes M P ps) (c : ColumnType M) :
    c ∈ pairSupport M wf ps ↔ c ∈ columnSupport M P wf := by
  constructor
  · intro h
    obtain ⟨p,hp,hc⟩ := List.mem_flatMap.mp h
    have hm := (henc.1 p hp).1
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hc
    rcases hc with h | h
    · exact List.mem_ofFn.mpr ⟨p.1,(pairColumn_eq M P wf p hm).symm.trans h.symm⟩
    · exact List.mem_ofFn.mpr ⟨p.2.1,(pairColumn_swap_eq M P wf p hm).symm.trans h.symm⟩
  · intro h
    obtain ⟨i,hi⟩ := List.mem_ofFn.mp h
    obtain ⟨p,hp,hp'⟩ := henc.2 i
    have hm := (henc.1 p hp).1
    apply List.mem_flatMap.mpr
    refine ⟨p,hp,?_⟩
    rcases hp' with hp' | hp'
    · exact List.mem_cons.mpr (Or.inl (hi.symm.trans
        ((congrArg (columnType M P wf) hp').symm.trans
          (pairColumn_eq M P wf p hm).symm)))
    · apply List.mem_cons.mpr
      right
      apply List.mem_cons.mpr
      left
      exact hi.symm.trans ((congrArg (columnType M P wf) hp').symm.trans
        (pairColumn_swap_eq M P wf p hm).symm)

/-- Integer support key for efficient memo lookup. A lookup is only a hint;
the returned certificate is still verified on the actual column list. -/
def signedRowCode {M : Model} (r : Fin M.rows × ℤ) : ℕ :=
  2*r.1.val + if r.2 = 1 then 1 else 0

def columnCode (M : Model) (c : ColumnType M) : ℕ :=
  let x := signedRowCode (M := M) c.1
  let y := signedRowCode (M := M) c.2
  min x y * (2*M.rows) + max x y

def supportKey (M : Model) (S : List (ColumnType M)) : ℕ :=
  S.foldl (fun k c => k ||| (1 <<< columnCode M c)) 0

abbrev CertificateTable := Array (ℕ × List ℤ)

def lookupAux (table : CertificateTable) (key : ℕ) : ℕ → ℕ → ℕ → Option (List ℤ)
  | 0, _, _ => none
  | fuel+1, lower, upper =>
    if lower < upper then
      let mid := (lower+upper)/2
      let entry := table[mid]!
      if key = entry.1 then some entry.2
      else if key < entry.1 then lookupAux table key fuel lower mid
      else lookupAux table key fuel (mid+1) upper
    else none

def lookupCertificate (table : CertificateTable) (key : ℕ) : Option (List ℤ) :=
  lookupAux table key (table.size+1) 0 table.size

def rawY (M : Model) (entries : List ℤ) (i : Fin M.rows) : ℤ :=
  entries[i.val]!

def memoReject (M : Model) (wf : M.WellFormed) (table : CertificateTable)
    (ps : List (PairCode M)) : Bool :=
  let S := pairSupport M wf ps
  match lookupCertificate table (supportKey M S) with
  | none => false
  | some y => checkSupport M (rawY M y) S

theorem memoReject_sound (M : Model) (P : Pairing M) (wf : M.WellFormed)
    (table : CertificateTable) (ps : List (PairCode M))
    (henc : Encodes M P ps) (h : memoReject M wf table ps = true) :
    ¬ PositiveMetric P := by
  unfold memoReject at h
  dsimp only at h
  split at h
  · simp at h
  · rename_i y _
    exact dualSound M P (rawY M y) wf (checkSupport_sound M P wf (rawY M y)
      (pairSupport M wf ps) (pairSupport_exact M P wf ps henc) h)

def wfCheck (M : Model) : Bool :=
  decide (M.degrees.length = M.charges.length ∧ 7 ≤ M.rows ∧ 2 ≤ M.groups) &&
  M.leaves.all (fun e => decide (e.start < M.degrees.length ∧ e.finish < M.degrees.length ∧
    e.start ≠ e.finish ∧ e.row < M.rows ∧ e.group < M.groups))

theorem wfCheck_iff (M : Model) : wfCheck M = true ↔ M.WellFormed := by
  simp [wfCheck,Model.WellFormed,List.all_eq_true,and_assoc]

def checkModel (M : Model) (table : CertificateTable) : Bool :=
  if h : wfCheck M = true then
    let wf := (wfCheck_iff M).mp h
    (modelPartitions M).all (fun blocks =>
      !partitionPositive M blocks ||
      pairCheck (allowedPair M blocks) (eventsCheck M)
        (fun ps => paletteReject M blocks ps || memoReject M wf table ps)
        M.leaves.length (List.finRange M.leaves.length) [])
  else true

theorem checkModel_sound (M : Model) (table : CertificateTable)
    (h : checkModel M table = true) (C : Cover M) (P : Pairing M)
    (ha : Admissible M C P) (hm : PositiveMetric P) : Events P := by
  have hw := (wfCheck_iff M).mpr ha.1
  unfold checkModel at h
  rw [dif_pos hw] at h
  obtain ⟨blocks,hblocks,hfib,hcov⟩ := modelPartitions_complete M C P ha
  have hcheck := List.all_eq_true.mp h blocks hblocks
  have hp := partitionPositive_of_admissible M C P ha blocks hfib hcov
  simp only [hp,Bool.not_true,Bool.false_or] at hcheck
  apply pairCheck_sound M P (allowedPair M blocks) (eventsCheck M)
    (fun ps => paletteReject M blocks ps || memoReject M ha.1 table ps) (Events P)
    (allowedPair_of_admissible M C P ha blocks hfib hcov)
    (fun ps hmatch he => eventsCheck_sound M P ps hmatch he)
    (fun ps henc hf => by
      simp only [Bool.or_eq_true] at hf
      rcases hf with hbad | hdual
      · exact False.elim (paletteReject_sound M C P ha blocks hfib ps henc hbad)
      · exact False.elim (memoReject_sound M P ha.1 table ps henc hdual hm))
    M.leaves.length (List.finRange M.leaves.length) []
    (by simp) (by simp) (by simp [Matches]) (by simp) hcheck

/-- The list of external model/table data is untrusted; each concrete model
is checked exhaustively. Delta must separately prove coverage by this list. -/
def checkModels (data : List (Model × CertificateTable)) : Bool :=
  data.all (fun d => checkModel d.1 d.2)

theorem checkerSound (data : List (Model × CertificateTable)) :
    CheckerSound (data.map Prod.fst) (checkModels data) := by
  intro h M hM C P ha hm
  obtain ⟨d,hd,he⟩ := List.mem_map.mp hM
  subst M
  exact checkModel_sound d.1 d.2 (List.all_eq_true.mp h d hd) C P ha hm

def sampleData : List (Model × CertificateTable) :=
  [(model273, cert273)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
theorem sample273_checked : checkModels sampleData = true := by decide

theorem sample273_finiteClaim : FiniteClaim (sampleData.map Prod.fst) Admissible :=
  checkerSound sampleData sample273_checked

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
set_option profiler true in
theorem largest35_checked : checkModel generatedModel35 certificates9 = true := by decide

#print axioms largest35_checked
#print axioms sample273_checked
#print axioms sample273_finiteClaim
#print axioms checkerSound
#print axioms checkModel_sound
#print axioms memoReject_sound
#print axioms paletteReject_sound
#print axioms eventsCheck_sound
#print axioms pairCheck_sound
#print axioms allowedPair_of_admissible
#print axioms partitionPositive_of_admissible
#print axioms modelPartitions_complete
#print axioms partitionLists_complete
#print axioms checkSupport_sound
#print axioms checkDual_sound
#print axioms demandReject_negative_test
#print axioms demandReject_zero_test
#print axioms demandReject_zero_no_strict_test
#print axioms demandReject_positive_test
#print axioms dualSound
#print axioms demandReject_sound
#print axioms coverVectors_complete
#print axioms pairLists_complete
#print axioms finiteClaim_of_certificates

end
end CurvedDudeney.Epsilon
