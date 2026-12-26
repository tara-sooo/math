import audit.PhysicalMass
import audit.PhysicalPairs

/-! A single positive length per true band suffices. Its actual
two ports have this very length in either reading; no separate bound
on the length of one elementary target interval is an assumption. -/
namespace CurvedJ3.AuditRim.Rows
open AuditGap GapLongIndex
variable {B : Type*} {m n : Nat}

theorem src_length (tag : B×Bool→Bool) (s : Fin m ≃ {z // tag z=false})
    (t : Fin n ≃ {z // tag z=true}) (ell : B→ℝ) (i : Fin m) :
    numberLen (number tag s t) ell i.val=ell (s i).val.1 := by
  have h := original_length (number tag s t) ell (s i).val
  have eq : number tag s t (s i).val=finSumFinEquiv (Sum.inl i) := by
    simp [number,capSplit,(s i).property]
  rw [eq] at h; exact h

theorem dst_length (tag : B×Bool→Bool) (s : Fin m ≃ {z // tag z=false})
    (t : Fin n ≃ {z // tag z=true}) (ell : B→ℝ) (i : Fin n) :
    numberLen (number tag s t) ell (m+i.val)=ell (t i).val.1 := by
  have h := original_length (number tag s t) ell (t i).val
  have eq : number tag s t (t i).val=finSumFinEquiv (Sum.inr i) := by
    simp [number,capSplit,(t i).property]
  rw [eq] at h; exact h

theorem occ_le_row {I V : Type*} [Fintype I] [DecidableEq V] (row : I→V) (len : I→ℝ)
    (nn : ∀ i,0≤len i) {M : ℝ} (mass : ∀ v,(∑ i,if row i=v then len i else 0)=M) (i : I) :
    len i≤M := by
  classical
  let g := fun j=>if row j=row i then len j else 0
  have pos (j:I) : 0≤g j := by dsimp [g]; split <;> simp [nn]
  have sumNN (s : Finset I) : 0≤∑ j∈s,g j := by
    induction s using Finset.induction_on with
    | empty => simp
    | insert j s hj ih => rw [Finset.sum_insert hj]; exact add_nonneg (pos j) ih
  rw [←mass (row i)]
  calc
    len i = g i := by simp [g]
    _ ≤ (∑ j∈Finset.univ.erase i,g j)+g i := le_add_of_nonneg_left (sumNN _)
    _ = _ := Finset.sum_erase_add _ _ (Finset.mem_univ i)

theorem tipStart_of_capWord {a q : List Nat} (ha : a∈capWords q) :
    tipStart a=true := by
  obtain ⟨⟨i,w⟩,_,h⟩:=List.mem_flatMap.mp ha
  change a∈(if i%2=1 then (words (q.sum-1) w).map (List.cons i) else []) at h
  split at h
  next hi =>
    obtain ⟨v,_,rfl⟩:=List.mem_map.mp h
    simp [tipStart,hi]
  next => simp at h

#print axioms src_length
#print axioms dst_length
#print axioms occ_le_row
#print axioms tipStart_of_capWord
end CurvedJ3.AuditRim.Rows

namespace CurvedJ3.AuditRim.Rows
open AuditPort
private theorem eligible_counts (ys : List Occupancy) :
    source (eligible ys) ≤source ys ∧ target (eligible ys)≤target ys := by
  induction ys with
  | nil => simp [source,target,eligible]
  | cons x xs ih =>
    by_cases h : mixed x=true
    · simpa [source,target,eligible,h] using ih
    · have hr := ih.1; have ht:=ih.2
      simp only [source,target,eligible,List.filter_cons_of_neg h,List.map_cons,List.sum_cons]
      exact ⟨hr.trans (Nat.le_add_left _ _),ht.trans (Nat.le_add_left _ _)⟩

/-- The physical port predicate by itself contains both cap-size bounds. -/
theorem real_cross_bound {ys : List Occupancy} {c : Nat} (h : portTest ys c=true) :
    c≤min (source ys) (target ys) := by
  have step {d l : Nat} (hd : d≤l) : capBound d l≤l := by
    unfold capBound; split <;> omega
  simp only [portTest,Bool.and_eq_true_iff,decide_eq_true_eq] at h
  have hh : c≤capBound (source (eligible ys)) (source ys) ∧
      c≤capBound (target (eligible ys)) (target ys) := by tauto
  exact Nat.le_min.mpr ⟨hh.1.trans (step (eligible_counts ys).1),hh.2.trans (step (eligible_counts ys).2)⟩

#print axioms real_cross_bound
end CurvedJ3.AuditRim.Rows
