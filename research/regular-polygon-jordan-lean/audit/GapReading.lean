import audit.GapFast

/-! Both endpoint flags of a reindexed interval are tracked; a reversed
outgoing interval is the old incoming interval, not the old successor. -/
namespace CurvedJ3.AuditGap

theorem choose_accounted_reading {a q : List Nat} (tip : tipStart a=true)
    (ha : Accounts a q) (len : a.length=q.sum) :
    ∃ b ∈ readings a, b∈capWords q ∧ canonical b=true := by
  obtain ⟨b,rb,tb,cb⟩ := choose_reading tip
  have h := perm_of_reading rb
  have hb : Accounts b q := fun i => (h.count_eq i).symm.trans (ha i)
  have lb : b.length=q.sum := h.length_eq.symm.trans len
  refine ⟨b,rb,?_,cb⟩
  cases b with
  | nil => simp [tipStart] at tb
  | cons i w => exact capWord_mem (by simpa [tipStart] using tb) hb lb

theorem explicit_reading {a b : List Nat} (h : b ∈ readings a) :
    ∃ (rev : Bool) (k : Nat), b = (if rev then a.reverse else a).rotate k := by
  rcases mem_readings.mp h with ⟨k,h⟩|⟨k,h⟩
  · exact ⟨false,k,h.symm⟩
  · exact ⟨true,k,h.symm⟩

def oldSite (n : Nat) (rev : Bool) (k i : Nat) :=
  if rev then n-1-((i+k)%n) else (i+k)%n

def oldInterval (n : Nat) (rev : Bool) (k i : Nat) :=
  if rev then oldSite n rev k (i+1) else oldSite n rev k i

private theorem inverse_successor {n u : Nat} (h : u<n) :
    ((n-1-((u+1)%n))+1)%n = n-1-u := by
  by_cases e : u+1=n
  · have hn : 0<n := by omega
    have ep : n-1+1=n := by omega
    simp [e,ep,show n-1-u=0 by omega]
  · have h₁ : u+1<n := by omega
    have e₂ : n-1-(u+1)+1=n-1-u := by omega
    have h₂ : n-1-u<n := by omega
    simp [Nat.mod_eq_of_lt h₁,e₂,Nat.mod_eq_of_lt h₂]

/-- In the reversed reading the two incident flags are swapped, but the
underlying physical interval is exactly the original interval named here. -/
theorem oldEndpoints (n : Nat) (hn : 0<n) (rev : Bool) (k i : Nat) :
    if rev then
      oldInterval n rev k i = oldSite n rev k (i+1) ∧
      (oldInterval n rev k i+1)%n = oldSite n rev k i
    else
      oldInterval n rev k i = oldSite n rev k i ∧
      (oldInterval n rev k i+1)%n = oldSite n rev k (i+1) := by
  have hs : (i+1+k)%n = ((i+k)%n+1)%n := by rw [Nat.mod_add_mod]; congr 1; omega
  cases rev with
  | false => simp [oldInterval,oldSite,hs]
  | true => simp only [oldInterval,oldSite,if_true,hs,true_and]; exact inverse_successor (Nat.mod_lt _ hn)

#print axioms choose_accounted_reading
#print axioms oldEndpoints
end CurvedJ3.AuditGap
