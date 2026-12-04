import CurvedDudeney.Epsilon.Compact

set_option autoImplicit false
namespace CurvedDudeney.Epsilon

def rowModel (r : ℕ) : Model := ⟨[],[],[],r,0⟩

def signedColumns (M : Model) : List (ColumnType M) :=
  (List.finRange M.rows).flatMap (fun a =>
    (List.finRange M.rows).flatMap (fun b =>
      ([-1,1] : List ℤ).flatMap (fun s =>
        ([-1,1] : List ℤ).map (fun t => ((a,s),(b,t))))))

theorem signedColumns_mem (M : Model) (c : ColumnType M)
    (hs : c.1.2 = -1 ∨ c.1.2 = 1) (ht : c.2.2 = -1 ∨ c.2.2 = 1) :
    c ∈ signedColumns M := by
  rcases c with ⟨⟨a,s⟩,⟨b,t⟩⟩
  unfold signedColumns
  apply List.mem_flatMap.mpr
  refine ⟨a,by simp,?_⟩
  apply List.mem_flatMap.mpr
  refine ⟨b,by simp,?_⟩
  apply List.mem_flatMap.mpr
  refine ⟨s,by simpa using hs,?_⟩
  apply List.mem_map.mpr
  exact ⟨t,by simpa using ht,rfl⟩

/-- Certify the compressed masks once for a fixed row count. Bad-mask
omissions and spurious positive bits are rejected, not trusted. -/
def hintCheckModel (M : Model) (h : DualHint) : Bool :=
  let y := rawY M h.2.2.2
  (List.ofFn y).all (fun z => decide (-1 ≤ z ∧ z ≤ 1)) &&
  (signedColumns M).all (fun c =>
    let v := evalColumn M y c
    let k := columnCode M c
    (h.1.testBit k || decide (0 ≤ v)) &&
      (!h.2.1.testBit k || decide (0 < v))) &&
  demandReject (dualU M y) (dualV M y) (!h.2.2.1)

def hintCheck (r : ℕ) (h : DualHint) : Bool :=
  hintCheckModel (rowModel r) h

theorem hintCheck_sameRows (M : Model) (h : DualHint) :
    hintCheckModel M h = hintCheck M.rows h := by
  cases M
  rfl

/-- Only the row-count-specific certified list is used by the fast search. -/
def certifiedHints (r : ℕ) : List DualHint :=
  if r = 7 then r2Hints7 else if r = 8 then r2Hints8
  else if r = 9 then r2Hints9 else []

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
set_option profiler true in
theorem hints7_0_checked : r2Hints7_0.all (hintCheck 7) = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
set_option profiler true in
theorem hints7_1_checked : r2Hints7_1.all (hintCheck 7) = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
set_option profiler true in
theorem hints7_2_checked : r2Hints7_2.all (hintCheck 7) = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
set_option profiler true in
theorem hints7_3_checked : r2Hints7_3.all (hintCheck 7) = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
set_option profiler true in
theorem hints7_4_checked : r2Hints7_4.all (hintCheck 7) = true := by decide +kernel

theorem hints7_checked : r2Hints7.all (hintCheck 7) = true := by
  simp only [r2Hints7,List.all_append,Bool.true_and,hints7_0_checked,hints7_1_checked,hints7_2_checked,hints7_3_checked,hints7_4_checked]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
set_option profiler true in
theorem hints8_0_checked : r2Hints8_0.all (hintCheck 8) = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
set_option profiler true in
theorem hints8_1_checked : r2Hints8_1.all (hintCheck 8) = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
set_option profiler true in
theorem hints8_2_checked : r2Hints8_2.all (hintCheck 8) = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
set_option profiler true in
theorem hints8_3_checked : r2Hints8_3.all (hintCheck 8) = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
set_option profiler true in
theorem hints8_4_checked : r2Hints8_4.all (hintCheck 8) = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
set_option profiler true in
theorem hints8_5_checked : r2Hints8_5.all (hintCheck 8) = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
set_option profiler true in
theorem hints8_6_checked : r2Hints8_6.all (hintCheck 8) = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
set_option profiler true in
theorem hints8_7_checked : r2Hints8_7.all (hintCheck 8) = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
set_option profiler true in
theorem hints8_8_checked : r2Hints8_8.all (hintCheck 8) = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
set_option profiler true in
theorem hints8_9_checked : r2Hints8_9.all (hintCheck 8) = true := by decide +kernel

theorem hints8_checked : r2Hints8.all (hintCheck 8) = true := by
  simp only [r2Hints8,List.all_append,Bool.true_and,hints8_0_checked,hints8_1_checked,hints8_2_checked,hints8_3_checked,hints8_4_checked,hints8_5_checked,hints8_6_checked,hints8_7_checked,hints8_8_checked,hints8_9_checked]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
set_option profiler true in
theorem hints9_0_checked : r2Hints9_0.all (hintCheck 9) = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
set_option profiler true in
theorem hints9_1_checked : r2Hints9_1.all (hintCheck 9) = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
set_option profiler true in
theorem hints9_2_checked : r2Hints9_2.all (hintCheck 9) = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
set_option profiler true in
theorem hints9_3_checked : r2Hints9_3.all (hintCheck 9) = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
set_option profiler true in
theorem hints9_4_checked : r2Hints9_4.all (hintCheck 9) = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
set_option profiler true in
theorem hints9_5_checked : r2Hints9_5.all (hintCheck 9) = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
set_option profiler true in
theorem hints9_6_checked : r2Hints9_6.all (hintCheck 9) = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
set_option profiler true in
theorem hints9_7_checked : r2Hints9_7.all (hintCheck 9) = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
set_option profiler true in
theorem hints9_8_checked : r2Hints9_8.all (hintCheck 9) = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
set_option profiler true in
theorem hints9_9_checked : r2Hints9_9.all (hintCheck 9) = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
set_option profiler true in
theorem hints9_10_checked : r2Hints9_10.all (hintCheck 9) = true := by decide +kernel

theorem hints9_checked : r2Hints9.all (hintCheck 9) = true := by
  simp only [r2Hints9,List.all_append,Bool.true_and,hints9_0_checked,hints9_1_checked,hints9_2_checked,hints9_3_checked,hints9_4_checked,hints9_5_checked,hints9_6_checked,hints9_7_checked,hints9_8_checked,hints9_9_checked,hints9_10_checked]

theorem certifiedHints_valid (r : ℕ) :
    (certifiedHints r).all (hintCheck r) = true := by
  unfold certifiedHints
  split
  · rename_i h
    subst r
    exact hints7_checked
  split
  · rename_i h
    subst r
    exact hints8_checked
  split
  · rename_i h
    subst r
    exact hints9_checked
  · rfl

theorem foldKey_bit (M : Model) (S : List (ColumnType M)) (acc k : ℕ) :
    (S.foldl (fun a c => a ||| (1 <<< columnCode M c)) acc).testBit k = true ↔
    acc.testBit k = true ∨ ∃ c ∈ S, columnCode M c = k := by
  induction S generalizing acc with
  | nil => simp
  | cons c S ih =>
    rw [List.foldl_cons,ih,Nat.testBit_or,Nat.shiftLeft_eq]
    simp only [one_mul,Nat.testBit_two_pow,Bool.or_eq_true,decide_eq_true_eq,
      List.mem_cons]
    constructor
    · rintro ((ha | hc) | ⟨b,hb,hk⟩)
      · exact Or.inl ha
      · exact Or.inr ⟨c,Or.inl rfl,hc⟩
      · exact Or.inr ⟨b,Or.inr hb,hk⟩
    · rintro (ha | ⟨b,hb,hk⟩)
      · exact Or.inl (Or.inl ha)
      · rcases hb with rfl | hb
        · exact Or.inl (Or.inr hk)
        · exact Or.inr ⟨b,hb,hk⟩

theorem supportKey_bit (M : Model) (S : List (ColumnType M)) (k : ℕ) :
    (supportKey M S).testBit k = true ↔ ∃ c ∈ S, columnCode M c = k := by
  unfold supportKey
  rw [foldKey_bit,Nat.zero_testBit]
  simp

theorem no_intersection_bit (a b k : ℕ) (h : a &&& b = 0)
    (ha : a.testBit k = true) : b.testBit k = false := by
  have he := congrArg (fun x : ℕ => x.testBit k) h
  simpa [Nat.testBit_and,ha] using he

theorem hint_mask_sound (M : Model) (S : List (ColumnType M)) (h : DualHint)
    (hs : ∀ c ∈ S, (c.1.2 = -1 ∨ c.1.2 = 1) ∧
      (c.2.2 = -1 ∨ c.2.2 = 1))
    (hc : hintCheckModel M h = true)
    (hk : hintMayWork (supportKey M S) h = true) :
    checkSupport M (rawY M h.2.2.2) S = true := by
  simp only [hintCheckModel,Bool.and_eq_true] at hc
  have ht : (List.ofFn (rawY M h.2.2.2)).all
      (fun z => decide (-1 ≤ z ∧ z ≤ 1)) = true := by tauto
  have hcols : (signedColumns M).all (fun c =>
      let v := evalColumn M (rawY M h.2.2.2) c
      let k := columnCode M c
      (h.1.testBit k || decide (0 ≤ v)) &&
        (!h.2.1.testBit k || decide (0 < v))) = true := by tauto
  have hd : demandReject (dualU M (rawY M h.2.2.2))
      (dualV M (rawY M h.2.2.2)) (!h.2.2.1) = true := by tauto
  simp only [hintMayWork,Bool.and_eq_true,beq_iff_eq] at hk
  obtain ⟨hbad,hpos⟩ := hk
  have hcol (c : ColumnType M) (hm : c ∈ S) :
      (h.1.testBit (columnCode M c) ||
        decide (0 ≤ evalColumn M (rawY M h.2.2.2) c)) = true ∧
      (!h.2.1.testBit (columnCode M c) ||
        decide (0 < evalColumn M (rawY M h.2.2.2) c)) = true := by
    have hh := hs c hm
    have hv := List.all_eq_true.mp hcols c (signedColumns_mem M c hh.1 hh.2)
    simpa only [Bool.and_eq_true] using hv
  have hnn : S.all (fun c => decide (0 ≤ evalColumn M (rawY M h.2.2.2) c)) = true := by
    apply List.all_eq_true.mpr
    intro c hm
    have hbit := (supportKey_bit M S (columnCode M c)).mpr ⟨c,hm,rfl⟩
    have hz := no_intersection_bit _ _ _ hbad hbit
    simpa [hz] using (hcol c hm).1
  have hdem : demandReject (dualU M (rawY M h.2.2.2))
      (dualV M (rawY M h.2.2.2))
      (S.any (fun c => decide (0 < evalColumn M (rawY M h.2.2.2) c))) = true := by
    cases hn : h.2.2.1 with
    | true =>
      have hd' : demandReject (dualU M (rawY M h.2.2.2))
          (dualV M (rawY M h.2.2.2)) false = true := by simpa [hn] using hd
      cases hp : S.any (fun c => decide (0 < evalColumn M (rawY M h.2.2.2) c)) with
      | false => simpa [hp] using hd'
      | true =>
        unfold demandReject at hd' ⊢
        simp only [Bool.or_false, Bool.or_true, Bool.and_true, Bool.and_eq_true] at hd' ⊢
        tauto
    | false =>
      have hnz : supportKey M S &&& h.2.1 ≠ 0 := by
        have hp : (supportKey M S &&& h.2.1 != 0) = true := by simpa [hn] using hpos
        simpa using hp
      obtain ⟨k,hk⟩ := Nat.exists_testBit_of_ne_zero hnz
      have hb : (supportKey M S).testBit k = true ∧ h.2.1.testBit k = true := by
        simpa [Nat.testBit_and,Bool.and_eq_true] using hk
      obtain ⟨c,hm,hcode⟩ := (supportKey_bit M S k).mp hb.1
      have hp : decide (0 < evalColumn M (rawY M h.2.2.2) c) = true := by
        have hh := (hcol c hm).2
        simpa [hcode,hb.2] using hh
      have ha : S.any (fun c => decide (0 < evalColumn M (rawY M h.2.2.2) c)) = true :=
        List.any_eq_true.mpr ⟨c,hm,hp⟩
      simpa [ha,hn] using hd
  simp only [checkSupport,Bool.and_eq_true]
  exact ⟨⟨ht,hnn⟩,hdem⟩

theorem pairSupport_signed (M : Model) (P : Pairing M) (wf : M.WellFormed)
    (ps : List (PairCode M)) (he : Encodes M P ps) (c : ColumnType M)
    (hc : c ∈ pairSupport M wf ps) :
    (c.1.2 = -1 ∨ c.1.2 = 1) ∧ (c.2.2 = -1 ∨ c.2.2 = 1) := by
  obtain ⟨i,hi⟩ := List.mem_ofFn.mp ((pairSupport_exact M P wf ps he c).mp hc)
  rw [← hi]
  simp only [columnType]
  constructor <;> unfold Leaf.sign <;> split <;> simp

def certifiedReject (M : Model) (wf : M.WellFormed) (ps : List (PairCode M)) : Bool :=
  (certifiedHints M.rows).any (hintMayWork (supportKey M (pairSupport M wf ps)))

theorem certifiedReject_sound (M : Model) (P : Pairing M) (wf : M.WellFormed)
    (ps : List (PairCode M)) (he : Encodes M P ps)
    (h : certifiedReject M wf ps = true) : ¬ PositiveMetric P := by
  obtain ⟨hint,hh,hk⟩ := List.any_eq_true.mp h
  have hc := List.all_eq_true.mp (certifiedHints_valid M.rows) hint hh
  rw [← hintCheck_sameRows M hint] at hc
  have hgood := hint_mask_sound M (pairSupport M wf ps) hint
    (pairSupport_signed M P wf ps he) hc hk
  exact dualSound M P (rawY M hint.2.2.2) wf
    (checkSupport_sound M P wf _ _ (pairSupport_exact M P wf ps he) hgood)

#print axioms hints7_checked
#print axioms hints8_checked
#print axioms hints9_checked
#print axioms certifiedReject_sound

end CurvedDudeney.Epsilon
