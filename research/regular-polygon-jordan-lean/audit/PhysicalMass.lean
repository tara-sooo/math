import audit.PhysicalRows
import CurvedJ3.GapLeafRows
import Mathlib.Algebra.BigOperators.Fin

/-! Translate masses of full actual sides and a perfect matching of the
same numbered ports into the exact sideMass and Block hypotheses of the
finite triangle terminals. Row labels are 1-based on each cap, and the
target adds the entire number of source true sides, not source ports. -/
namespace CurvedJ3.AuditRim.Rows
open AuditGap GapMachine GapGeometry GapLeafRows GapLong GapLongIndex

private theorem rowNumbers_length (k : Nat) (a : List Nat) : (rowNumbers k a).length=a.length := by
  induction a generalizing k with
  | nil => rfl
  | cons t a ih => simp [rowNumbers,ih]

theorem source_row {m : Nat} {sh ys} (a b : List Nat) (i : Fin a.length) :
    row (layout m sh ys a b) i.val=rowAt a i.val := by
  change ((rowNumbers 0 a++rowNumbers m b).toArray[i.val]?).getD 0=_
  rw [List.getElem?_toArray,List.getElem?_append_left (by simp [rowNumbers_length]),
    rows_correct a 0 i]
  simp

theorem target_row {m : Nat} {sh ys} (a b : List Nat) (i : Fin b.length) :
    row (layout m sh ys a b) (a.length+i.val)=m+rowAt b i.val := by
  change ((rowNumbers 0 a++rowNumbers m b).toArray[a.length+i.val]?).getD 0=_
  rw [List.getElem?_toArray,List.getElem?_append_right (by simp [rowNumbers_length])]
  simp only [rowNumbers_length,Nat.add_sub_cancel_left]
  rw [rows_correct b m i]
  rfl

private theorem mass_list (rw : Nat→Nat) (len : Nat→ℝ) (u : Nat) (ps : List (Nat×Nat)) :
    sideMass rw len u ps=((pairEnds ps).map (fun i=>if rw i=u then len i else 0)).sum := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    rcases p with ⟨i,j⟩
    change _+_+sideMass rw len u ps = _+(_+((pairEnds ps).map _).sum)
    rw [ih,add_assoc]

private theorem range'_sum (s n : Nat) (f : Nat→ℝ) :
    ((List.range' s n).map f).sum = ∑ i : Fin n,f (s+i.val) := by
  rw [←List.sum_ofFn]
  apply congrArg List.sum
  apply List.ext_getElem
  · simp
  · intro i _ _
    simp

private theorem range_join (s t : Nat) :
    List.range' 0 s++List.range' s t=List.range (s+t) := by
  rw [List.range_eq_range']
  exact (by simpa only [Nat.zero_add] using List.range'_append_1 (s:=0) (m:=s) (n:=t))

theorem matched_mass {m : Nat} {sh ys} (a b : List Nat) (len : Nat→ℝ)
    (P : List (Nat×Nat)) (cover : (pairEnds P).Perm (List.range (a.length+b.length))) (u : Nat) :
    sideMass (row (layout m sh ys a b)) len u P =
     (∑ i : Fin a.length,if rowAt a i.val=u then len i.val else 0) +
     (∑ i : Fin b.length,if m+rowAt b i.val=u then len (a.length+i.val) else 0) := by
  let w := fun i => if row (layout m sh ys a b) i=u then len i else 0
  rw [mass_list]
  change ((pairEnds P).map w).sum=_
  rw [(cover.map w).sum_eq,←range_join a.length b.length,List.map_append,List.sum_append,
    range'_sum,range'_sum]
  dsimp only [w,Nat.zero_add]
  apply congrArg₂ (·+·)
  · apply Finset.sum_congr rfl
    intro i _
    rw [Nat.zero_add,source_row a b i]
  · apply Finset.sum_congr rfl
    intro i _
    rw [target_row a b i]

theorem rowId_value (a : List Nat) (tip₀ : tipStart a=true) (i : Fin a.length) :
    (rowId a tip₀ i).val+1=rowAt a i.val := by
  have h := row_pos a tip₀ i.val
  change rowAt a i.val-1+1=_
  omega

/-- All real mass inputs can be supplied once by measured_rows for the two
readings of the original polygons' sides. No additional numeric checksum for
each paired row is a premise. -/
def actual_lengths {m : Nat} {sh ys} (a b : List Nat) (ha : tipStart a=true) (hb : tipStart b=true)
    (sm : m=numberTips a) (len : Nat→ℝ) (A B : ℝ) (one : A≠B) (two : A≠B+B)
    (P : List (Nat×Nat)) (cover : (pairEnds P).Perm (List.range (a.length+b.length)))
    (mates : ∀ i j,(i,j)∈P→len i=len j)
    (S : ∀ j : Fin (numberTips a),(∑ i,if rowId a ha i=j then len i.val else 0)=A)
    (T : ∀ j : Fin (numberTips b),(∑ i,if rowId b hb i=j then len (a.length+i.val) else 0)=B) :
    Lengths (layout m sh ys a b) P where
  len := len
  A := A
  B := B
  neOne := one
  neTwo := two
  paired := mates
  source u hu hv := by
    change u≤m at hv
    let j : Fin (numberTips a) := ⟨u-1,by omega⟩
    have L : (∑ i : Fin a.length,if rowAt a i.val=u then len i.val else 0)=A := by
      rw [←S j]
      apply Finset.sum_congr rfl
      intro i _
      have eq : rowAt a i.val=u ↔ rowId a ha i=j := by
        have hi := rowId_value a ha i
        constructor
        · intro e; apply Fin.ext; change _=u-1; omega
        · intro e; have := congrArg Fin.val e; change _=u-1 at this; omega
      by_cases e : rowAt a i.val=u
      · rw [if_pos e,if_pos (eq.mp e)]
      · rw [if_neg e,if_neg (fun h=>e (eq.mpr h))]
    have R (i : Fin b.length) : m+rowAt b i.val≠u := by have := row_pos b hb i.val; omega
    rw [matched_mass a b len P cover u,L]
    simp [R]
  target v hv hvseen := by
    change m<v at hv
    have bound (k : Nat) (hk : k<a.length+b.length) :
        row (layout m sh ys a b) k≤m+numberTips b := by
      by_cases h : k<a.length
      · rw [source_row a b ⟨k,h⟩]
        have z : rowAt a k≤m := sm ▸ pref_mono a h
        exact z.trans (Nat.le_add_right _ _)
      · let j : Fin b.length := ⟨k-a.length,by omega⟩
        have e : a.length+j.val=k := by dsimp [j]; omega
        rw [←e,target_row a b]
        exact Nat.add_le_add_left (pref_mono b j.isLt) _
    obtain ⟨x,i,j,hp,inc⟩ := hvseen
    have ii : i<a.length+b.length := List.mem_range.mp (cover.mem_iff.mp
      (List.mem_flatMap.mpr ⟨(i,j),hp,(by simp)⟩))
    have jj : j<a.length+b.length := List.mem_range.mp (cover.mem_iff.mp
      (List.mem_flatMap.mpr ⟨(i,j),hp,(by simp)⟩))
    have top : v≤m+numberTips b := inc.elim (fun h=>h.1 ▸ bound i ii) (fun h=>h.2 ▸ bound j jj)
    let q : Fin (numberTips b) := ⟨v-m-1,by omega⟩
    have R : (∑ t : Fin b.length,if m+rowAt b t.val=v then len (a.length+t.val) else 0)=B := by
      rw [←T q]
      apply Finset.sum_congr rfl
      intro t _
      have eq : m+rowAt b t.val=v ↔ rowId b hb t=q := by
        have hi := rowId_value b hb t
        constructor
        · intro e; apply Fin.ext; change _=v-m-1; omega
        · intro e; have := congrArg Fin.val e; change _=v-m-1 at this; omega
      by_cases e : m+rowAt b t.val=v
      · rw [if_pos e,if_pos (eq.mp e)]
      · rw [if_neg e,if_neg (fun h=>e (eq.mpr h))]
    have L (t : Fin a.length) : rowAt a t.val≠v := by
      have z : rowAt a t.val≤m := sm ▸ pref_mono a t.isLt
      omega
    rw [matched_mass a b len P cover v,R]
    simp [L]

private theorem sum_selected (xs : List Nat) (l : Nat→ℝ) (p : Nat→Bool) :
    (xs.map (fun j=>if p j then l j else 0)).sum = ((xs.filter p).map l).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih => cases e : p x <;> simp [e,ih]

theorem interval_mass {N s t : Nat} (lim : s+t≤N) (l : Nat→ℝ) :
    (∑ i : Fin N, if s≤i.val ∧ i.val<s+t then l i.val else 0) =
    ((List.range' s t).map l).sum := by
  let pred := fun j : Nat=>decide (s≤j ∧ j<s+t)
  have eq : ((List.range' 0 N).filter pred).Perm (List.range' s t) := by
    apply (List.perm_ext_iff_of_nodup
      (List.Nodup.filter _ (List.nodup_range' 1 (by decide))) (List.nodup_range' 1 (by decide))).2
    intro i
    simp only [List.mem_filter,List.mem_range'_1,pred,decide_eq_true_eq]
    omega
  have h := range'_sum 0 N (fun j=>if pred j then l j else 0)
  simp only [Nat.zero_add] at h
  calc
    _ = ((List.range' 0 N).map (fun j=>if pred j then l j else 0)).sum := by simpa [pred] using h.symm
    _ = _ := (sum_selected _ _ _).trans ((eq.map l).sum_eq)

private theorem bump_triangle {a : List Nat} {s t u : Nat} (H : TipOrder a s t u)
    {i : Nat} (hi : i<a.length) :
    digit a i%2=if i=0 ∨ i=s ∨ i=s+t then 1 else 0 := by
  have e := H.positions i hi
  unfold tip at e
  have m := Nat.mod_lt (digit a i) (by decide : 0<2)
  split_ifs with h
  · simpa using e.mpr h
  · by_contra ne
    have one : digit a i%2=1 := by omega
    exact h (e.mp (by simp [one]))

private theorem three_bumps (s t i : Nat) (_hs : 0<s) (ht : 0<t) :
    (if i<s then 1 else if i<s+t then 2 else 3)+
      (if i+1=0 ∨ i+1=s ∨ i+1=s+t then 1 else 0) =
        if i+1<s then 1 else if i+1<s+t then 2 else 3 := by
  by_cases a : i+1<s
  · have b : i<s := by omega
    have c : ¬(i+1=0 ∨ i+1=s ∨ i+1=s+t) := by omega
    simp only [if_pos a,if_pos b,if_neg c]
  · by_cases b : i+1=s
    · have c : i<s := by omega
      have e : i+1<s+t := by omega
      rw [if_neg a,if_pos c,if_pos e,if_pos (Or.inr (Or.inl b))]
    · have c : ¬i<s := by omega
      by_cases d : i+1<s+t
      · have e : i<s+t := by omega
        have f : ¬(i+1=0 ∨ i+1=s ∨ i+1=s+t) := by omega
        rw [if_neg a,if_neg c,if_pos d,if_pos e,if_neg f]
      · by_cases e : i+1=s+t
        · have f : i<s+t := by omega
          rw [if_neg a,if_neg c,if_neg d,if_pos f,if_pos (Or.inr (Or.inr e))]
        · have f : ¬i<s+t := by omega
          have g : ¬(i+1=0 ∨ i+1=s ∨ i+1=s+t) := by omega
          rw [if_neg a,if_neg c,if_neg d,if_neg f,if_neg g]

theorem triangle_row {a : List Nat} {s t u : Nat} (H : TipOrder a s t u)
    {i : Nat} (hi : i<a.length) : rowAt a i=if i<s then 1 else if i<s+t then 2 else 3 := by
  have hs := H.hs; have ht := H.ht
  induction i with
  | zero => have h := bump_triangle H hi
            simp [rowAt,pref_step,h,hs] at *
  | succ i ih =>
    change i+1<a.length at hi
    change rowAt a (i+1)=if i+1<s then 1 else if i+1<s+t then 2 else 3
    calc
      rowAt a (i+1)=rowAt a i+digit a (i+1)%2 := pref_step a (i+1)
      _ = (if i<s then 1 else if i<s+t then 2 else 3)+
          (if i+1=0 ∨ i+1=s ∨ i+1=s+t then 1 else 0) :=
        congrArg₂ (·+·) (ih (by omega)) (bump_triangle H hi)
      _ = _ := three_bumps s t i hs ht

/-- The three intervals in the checker's exact 0-based order, with
nonempty rows, strict positivity of every original band, and the complete
unchanged source side length. -/
theorem triangle_blocks {a : List Nat} {s t u : Nat} (H : TipOrder a s t u)
    (tip₀ : tipStart a=true) (three : numberTips a=3) (len : Nat→ℝ) (A : ℝ)
    (pos : ∀ i : Fin a.length,0<len i.val)
    (mass : ∀ j : Fin (numberTips a),(∑ i,if rowId a tip₀ i=j then len i.val else 0)=A) :
    Block len A (List.range' 0 s) ∧ Block len A (List.range' s t) ∧ Block len A (List.range' (s+t) u) := by
  have hs := H.hs; have ht := H.ht; have hu := H.hu; have sz := H.len
  have block (r w v : Nat) (vr : 0<v) (vl : v≤3) (hw : 0<w) (end' : r+w≤a.length)
      (hit : ∀ i : Fin a.length,rowAt a i.val=v ↔ r≤i.val ∧ i.val<r+w) :
      Block len A (List.range' r w) := by
    refine ⟨(fun e=>by have h:=congrArg List.length e; simp at h; omega),?_,?_⟩
    · intro i h
      refine pos ⟨i,?_⟩
      have e := List.mem_range'_1.mp h
      omega
    · rw [←interval_mass end']
      let q : Fin (numberTips a) := ⟨v-1,by omega⟩
      rw [←mass q]
      apply Finset.sum_congr rfl
      intro i _
      have h : rowId a tip₀ i=q ↔ r≤i.val ∧ i.val<r+w := by
        rw [←hit i]
        have e := rowId_value a tip₀ i
        constructor
        · intro hh; have tt:=congrArg Fin.val hh; change _=v-1 at tt; omega
        · intro hh; apply Fin.ext; change _=v-1; omega
      by_cases p : rowId a tip₀ i=q
      · rw [if_pos (h.mp p),if_pos p]
      · rw [if_neg (fun hh=>p (h.mpr hh)),if_neg p]
  refine ⟨block 0 s 1 (by omega) (by omega) hs (by omega) ?_,
    block s t 2 (by omega) (by omega) ht (by omega) ?_,
    block (s+t) u 3 (by omega) (by omega) hu (by omega) ?_⟩ <;>
    intro i <;> rw [triangle_row H i.isLt] <;> have := i.isLt <;> split_ifs <;> omega

#print axioms matched_mass
#print axioms actual_lengths
#print axioms triangle_blocks
end CurvedJ3.AuditRim.Rows
