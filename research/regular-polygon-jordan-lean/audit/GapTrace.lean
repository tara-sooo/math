import audit.GapWords

namespace CurvedJ3.AuditGap

theorem perm_of_removal {α : Type} {x : α} {xs ys : List α}
    (h : (x,ys) ∈ removals xs) : xs.Perm (x::ys) := by
  induction xs generalizing ys with
  | nil => simp [removals] at h
  | cons a l ih =>
    simp only [removals,List.mem_cons,List.mem_map] at h
    rcases h with h|⟨⟨u,v⟩,hm,h⟩
    · cases h; exact .refl _
    · cases h
      exact ((ih hm).cons a).trans (.swap _ _ _)

/-- A list of physical pairs can always be read starting at the first
remaining interval: choose its mate, then recursively peel that pair. -/
inductive Trace (L : Layout) : List Nat → List (Nat × Nat) → List (Nat × Nat) → Prop where
  | done (ps) : Trace L [] ps ps
  | step {i j : Nat} {is ys ps qs} (pick : (j,ys) ∈ removals is)
      (key : L.keys[i]?.getD 0 = L.keys[j]?.getD 0)
      (next : Trace L ys ((i,j)::ps) qs) : Trace L (i::is) ps qs

theorem search_complete {L : Layout} {rest : List Nat} {ps qs : List (Nat×Nat)}
    (h : Trace L rest ps qs) {fuel : Nat} (hlen : rest.length≤2*fuel)
    (hf : leaf L qs = true) : pairSearch L fuel rest ps = true := by
  induction h generalizing fuel with
  | done ps => cases fuel <;> simp [pairSearch,hf]
  | @step i j is ys ps qs hp hk hn ih =>
    have hl := (perm_of_removal hp).length_eq
    cases fuel with
    | zero => simp at hlen
    | succ k =>
      apply List.any_eq_true.mpr
      refine ⟨(j,ys),hp,?_⟩
      simp only [hk,beq_self_eq_true]
      apply ih _ hf
      simp only [List.length_cons] at hlen hl
      omega

private def bitFold (L : Layout) (is : List Nat) (z : Nat) : Nat :=
  is.foldl (fun a i => a ^^^ mask (L.keys[i]?.getD 0)) z

private theorem bitFold_perm {L : Layout} {a b : List Nat} (p : a.Perm b) (z : Nat) :
    bitFold L a z = bitFold L b z := by
  apply p.foldl_eq'
  intro x _ y _ t
  rw [Nat.xor_assoc, Nat.xor_comm (mask (L.keys[x]?.getD 0)), ← Nat.xor_assoc]

theorem trace_key_parity {L : Layout} {is : List Nat} {ps qs : List (Nat×Nat)}
    (h : Trace L is ps qs) (z : Nat) :
    is.foldl (fun a i => a ^^^ mask (L.keys[i]?.getD 0)) z = z := by
  change bitFold L is z = z
  induction h generalizing z with
  | done ps => rfl
  | @step i j is ys ps qs hp hk hn ih =>
    have hp' := (perm_of_removal hp).cons i
    rw [bitFold_perm hp' z]
    simp only [bitFold,List.foldl_cons,hk,Nat.xor_assoc,Nat.xor_self,Nat.xor_zero]
    exact ih z

private theorem erase_mem_removals {i : Nat} {xs : List Nat} (h : i∈xs) :
    (i,xs.erase i) ∈ removals xs := by
  induction xs with
  | nil => simp at h
  | cons x xs ih =>
    by_cases e : x=i
    · subst x
      simp [removals]
    · have htail : i∈xs := by simpa [e,Ne.symm e] using h
      simp only [removals,List.mem_cons,List.mem_map]
      right
      refine ⟨(i,xs.erase i),ih htail,?_⟩
      simp [e]

/-- An actual involutive fixed-point-free matching produces a trace of
equal-key intervals. The output contains precisely physical mate pairs
(and the supplied accumulator), not algebraically fabricated moves. -/
theorem trace_of_involution {L : Layout} (f : Nat→Nat)
    (hinv : Function.Involutive f) (xs : List Nat) (ps : List (Nat×Nat))
    (hd : xs.Nodup) (hc : ∀ x∈xs, f x∈xs) (hn : ∀ x∈xs, f x≠x)
    (hk : ∀ x∈xs, L.keys[x]?.getD 0 = L.keys[f x]?.getD 0) :
    ∃ qs, Trace L xs ps qs ∧ ∀ p ∈ qs, p ∈ ps ∨ f p.1=p.2 := by
  cases xs with
    | nil => exact ⟨ps,.done _,fun p h => Or.inl h⟩
    | cons x xs =>
      have fx : f x ∈ xs := by
        have a := hc x (by simp)
        simpa [hn x (by simp)] using a
      have ht := List.nodup_cons.mp hd
      let ys := xs.erase (f x)
      have sub (a) (h : a ∈ ys) : a ∈ x::xs :=
        List.mem_cons_of_mem _ (List.mem_of_mem_erase h)
      have closed (a) (h : a ∈ ys) : f a ∈ ys := by
        have rr := ht.2.mem_erase_iff.mp h
        have ab : a≠x := by rintro rfl; exact ht.1 rr.2
        have fy : f a≠x := by
          intro he
          have t := congrArg f he
          exact rr.1 (by simpa [hinv a] using t)
        have fb : f a≠f x := fun he => ab (hinv.injective he)
        apply ht.2.mem_erase_iff.mpr
        exact ⟨fb,by simpa [fy] using hc a (sub a h)⟩
      have len : ys.length < (x::xs).length := by
        have le := List.length_erase_le (l:=xs) (a:=f x)
        simpa [ys] using Nat.lt_succ_of_le le
      obtain ⟨out,tr,mem⟩ := trace_of_involution f hinv ys ((x,f x)::ps) (List.Nodup.erase _ ht.2) closed
        (fun a h => hn a (sub a h)) (fun a h => hk a (sub a h))
      refine ⟨out,.step (erase_mem_removals fx) (hk x (by simp)) tr,?_⟩
      intro p hp
      rcases mem p hp with h|h
      · rcases List.mem_cons.mp h with rfl|h
        · exact Or.inr rfl
        · exact Or.inl h
      · exact Or.inr h

termination_by xs.length
decreasing_by
  subst_vars
  simpa only using len

#print axioms trace_of_involution
#print axioms search_complete
end CurvedJ3.AuditGap
