import CurvedJ3.GapPrimitives

namespace CurvedJ3.GapMachine
open AuditGap
private def leafFrom (L : Layout) (ps : List (Nat × Nat)) (s : State) : Bool := Id.run do
  let co i := L.colors[i]?.getD 0
  let su i := L.succ[i]?.getD 0
  let rw i := L.rows[i]?.getD 0
  let mut cross := s.1
  let mut gp := s.2.1
  let mut rows := s.2.2
  for (i,j) in ps do
    if (i<L.l) != (j<L.l) then cross := true
    let ri := rw i
    let rj := rw j
    rows := addAdj (addAdj rows ri rj) rj ri
    for u in [i,su i] do
      for v in [j,su j] do
        if co u == co v then gp := addAdj (addAdj gp u v) v u
  if !cross && !L.bothNeg then return false
  for i in [:L.k] do
    let h := co i
    if !(L.neg[h]?.getD false) then
      let card := L.sizes[h]?.getD 0
      let a := gp[i]?.getD 0
      if 1 < card && inside a (mask i) then return false
      if 2 < card then
        for j in [i+1:L.k] do
          if co j == h && inside (a ||| (gp[j]?.getD 0)) (mask i ||| mask j) then
            return false
  -- For the two triangular rows under consideration L/M is neither 1 nor 2.
  -- Here we only test whether the image is exactly one or two whole target sides.
  for u in [1:L.m+1] do
    let vMask := rows[u]?.getD 0
    if vMask != 0 then
      let mut num := 0
      let mut complete := true
      for v in [1:L.k+1] do
        if (vMask &&& mask v) != 0 then
          num := num+1
          if v≤L.m || (rows[v]?.getD 0) != mask u then complete := false
      if complete && num≤2 then return false
  return true

private theorem base_eq (L : Layout) (s : State) :
    leafFrom L [] s = leafState L s := by
  simp only [leafFrom,leafState,List.forIn_nil,pure_bind]
  congr 2
  congr 8 <;> try rfl
  · funext i t
    dsimp only [smallBody,col,atN,pass,fail]
    split_ifs <;> try rfl
    all_goals congr 3 <;> try rfl
    all_goals (funext q; obtain ⟨o,z⟩:=q; cases o <;> rfl)
  · funext t
    obtain ⟨o,z⟩:=t
    cases o <;> try rfl
    dsimp only
    congr 8 <;> try rfl
    all_goals (funext q; obtain ⟨o,z⟩:=q; cases o <;> rfl)

private theorem cons_eq (L : Layout) (p : Nat×Nat) (ps : List (Nat×Nat)) (s : State) :
    leafFrom L (p::ps) s = leafFrom L ps (tick L s p) := by
  obtain ⟨i,j⟩:=p
  obtain ⟨c,g,r⟩:=s
  unfold leafFrom
  simp only [List.forIn_cons,List.forIn_nil]
  -- Rewrite guards as booleans rather than equalities of colors.
  cases h : ((i<L.l)!=(j<L.l)) <;>
    cases h₁ : (col L i == col L j) <;> cases h₂ : (col L i == col L (nx L j)) <;>
    cases h₃ : (col L (nx L i) == col L j) <;> cases h₄ : (col L (nx L i) == col L (nx L j)) <;>
    simp only [tick,col,nx,row,putColor,put] at h₁ h₂ h₃ h₄ ⊢ <;>
    simp only [h,h₁,h₂,h₃,h₄,Bool.false_eq_true,if_true,if_false,Id.run,List.forIn_cons,List.forIn_nil] <;> rfl

theorem leaf_eq (L : Layout) (ps : List (Nat × Nat)) : leaf L ps = leafState L (build L ps) := by
  change leafFrom L ps (start L) = _
  have go (xs : List (Nat×Nat)) (s : State) : leafFrom L xs s = leafState L (xs.foldl (tick L) s) := by
    induction xs generalizing s with
    | nil => exact base_eq L s
    | cons p ps ih => rw [cons_eq]; exact ih _
  exact go _ _

private theorem list_pass {α : Type} (xs : List α) (f : α → Probe → Id (ForInStep Probe))
    (h : ∀ x∈xs, f x (none,())=pass) :
    forIn (m:=Id) xs (none,()) f = (none,()) := by
  induction xs with
  | nil => rfl
  | cons a as ih =>
    rw [List.forIn_cons,h a (by simp)]
    exact ih fun x hx => h x (by simp [hx])

private theorem range_pass (a b : Nat) (f : Nat → Probe → Id (ForInStep Probe))
    (h : ∀ x, a≤x → x<b → f x (none,())=pass) :
    forIn (m:=Id) [a:b] (none,()) f = (none,()) := by
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  apply list_pass
  intro x hx
  obtain ⟨t,ht,rfl⟩ := List.mem_range'.mp hx
  apply h <;> simp [Std.Legacy.Range.size] at ht ⊢ <;> omega

private theorem small_pass {L : Layout} {g : Array Nat} (H : Bounds L g) {i : Nat} (hi : i<L.k) :
    smallBody L g i (none,()) = pass := by
  unfold smallBody
  by_cases hn : L.neg[col L i]?.getD false=false
  · simp only [hn,Bool.not_false,if_true]
    by_cases hc : 1 < L.sizes[col L i]?.getD 0
    · simp only [hc, decide_true, Bool.true_and,H.one i hi hn hc,Bool.false_eq_true,if_false]
      by_cases h2 : 2 < L.sizes[col L i]?.getD 0
      · simp only [h2,if_true]
        rw [range_pass]
        · rfl
        · intro j hij hj
          by_cases h : col L j=col L i
          · simp [h,H.two i j (by omega) hj hn h.symm h2]
          · simp [h]
      · simp [h2,pass ] <;> rfl
    · have hn2 : ¬(2<L.sizes[col L i]?.getD 0) := by omega
      simp [hc,hn2,pass ] <;> rfl
  · have hneg : L.neg[col L i]?.getD false = true := by cases e : L.neg[col L i]?.getD false <;> simp_all
    simp [hneg,pass ] <;> rfl

/-- The only remaining machine guard is the local one/two full-target test. -/
theorem pass_of_bounds {L : Layout} {ps : List (Nat×Nat)}
    (hc : (build L ps).1=true ∨ L.bothNeg=true) (hs : Bounds L (build L ps).2.1)
    (hr : ∀ u, 1≤u → u≤L.m → rowBody L (build L ps).2.2 u (none,())=pass) : leaf L ps = true := by
  rw [leaf_eq]
  change leafState L (build L ps) = true
  unfold leafState
  have h₀ : (!(build L ps).1 && !L.bothNeg) = false := by rcases hc with h|h <;> simp [h]
  simp only [h₀,Bool.false_eq_true,if_false]
  have hj := range_pass 0 L.k (smallBody L (build L ps).2.1) (fun i _ hi => small_pass hs hi)
  have hk := range_pass 1 (L.m+1) (rowBody L (build L ps).2.2) (fun i ha hb => hr i ha (by omega))
  rw [hj]
  change (match (forIn (m:=Id) [1:L.m+1] (none,()) (rowBody L (build L ps).2.2)).1 with
    | some r => r | none => true)=true
  rw [hk]
end CurvedJ3.GapMachine
