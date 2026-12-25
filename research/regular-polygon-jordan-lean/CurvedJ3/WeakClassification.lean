import CurvedJ3.SmallLedgers
import CurvedJ3.FiniteLedger
import CurvedJ3.WeakLedger

namespace CurvedJ3.CellLedger

/-- Tables are representatives up to permutation, and empty for other pairs. -/
def candidateLedgers (m n : ℕ) : List (List Cell) :=
  if m=3 ∧ n=4 then table34 else if m=3 ∧ n=6 then table36 else
    if m=4 ∧ n=6 then table46 else []

/-- Negative Euler topology in any real weak-angle ledger with at most three
pieces (the two- and three-piece budgets) must have one of only 22 signatures.
Crucially, this transfers only the geometric counts (r,v,w,p+q); it does not
identify the virtual resource distribution with the actual one. -/
theorem weak_negative_classification {m n b : ℕ} (hm : 3≤m) (hmn : m<n)
    (hb : b=2 ∨ b=4) (L : List Cell) (hval : ∀ a ∈ L, WeakValid m n a)
    (hr : total Cell.r L=m) (hv : total Cell.v L=n)
    (hs : total Cell.p L+total Cell.q L=b+b)
    (hn : ∃ a ∈ L, Negative a) :
    Exceptional m n b ∧
      ∃ T ∈ candidateLedgers m n, (L.map shape).Perm (T.map shape) := by
  obtain ⟨K,hsh,hvalid,kr,kv,kp,kq⟩ := weak_to_virtual hm (by omega) L hval hr hv hs
  have hkneg := negative_of_shapes hsh hn
  have hex := negative_only_three_pairs hm hmn hb K hvalid kr kv kp kq hkneg
  refine ⟨hex,?_⟩
  rcases hex with ⟨rfl,h|h|h⟩
  · rcases h with ⟨rfl,rfl⟩
    obtain ⟨T,ht,hperm⟩ := negative_cases_3_4 K hvalid kr kv kp kq hkneg
    exact ⟨T,by simpa [candidateLedgers] using ht,hsh ▸ hperm.map shape⟩
  · rcases h with ⟨rfl,rfl⟩
    obtain ⟨T,ht,hperm⟩ := negative_cases_3_6 K hvalid kr kv kp kq hkneg
    exact ⟨T,by simpa [candidateLedgers] using ht,hsh ▸ hperm.map shape⟩
  · rcases h with ⟨rfl,rfl⟩
    obtain ⟨T,ht,hperm⟩ := negative_cases_4_6 K hvalid kr kv kp kq hkneg
    exact ⟨T,by simpa [candidateLedgers] using ht,hsh ▸ hperm.map shape⟩

/-- On a signature (r,v,w,s), classify the sign of twice the Euler
characteristic without attempting to read a virtual resource as physical. -/
def shapeNeg (x : ℕ × ℕ × ℕ × ℕ) : Bool := decide (x.1+x.2.1+x.2.2.1 < x.2.2.2)
def shapeUnit (x : ℕ × ℕ × ℕ × ℕ) : Bool := decide
  (x.1+x.2.1+x.2.2.1+2=x.2.2.2 ∨ x.1+x.2.1+x.2.2.1=x.2.2.2+2)

private theorem unit_table :
    (table34++table36++table46).all (fun row =>
      let G := row.map shape
      decide (G.countP shapeNeg = 1) && G.all shapeUnit) = true := by rfl

/-- The exceptional topological configuration inferred from the ledger has
exactly one χ=-1 component (counted with multiplicity) and every other
component has χ=1. In particular no annulus or Möbius strip can coexist with a
negative component at this stage. -/
theorem weak_negative_unit {m n b : ℕ} (hm : 3≤m) (hmn : m<n)
    (hb : b=2 ∨ b=4) (L : List Cell) (hval : ∀ a ∈ L, WeakValid m n a)
    (hr : total Cell.r L=m) (hv : total Cell.v L=n)
    (hs : total Cell.p L+total Cell.q L=b+b)
    (hn : ∃ a ∈ L, Negative a) :
    (L.map shape).countP shapeNeg=1 ∧ (∀ a ∈ L, shapeUnit (shape a)=true) := by
  obtain ⟨he,T,hT,hperm⟩ := weak_negative_classification hm hmn hb L hval hr hv hs hn
  have hall : T ∈ table34++table36++table46 := by
    unfold candidateLedgers at hT
    split_ifs at hT <;> simp_all
  have z := List.all_eq_true.mp unit_table T hall
  simp only [Bool.and_eq_true_iff,decide_eq_true_eq] at z
  refine ⟨(hperm.countP_eq _).trans z.1,?_⟩
  intro x hx
  exact List.all_eq_true.mp z.2 _ (hperm.mem_iff.mp (List.mem_map.mpr ⟨x,hx,rfl⟩))

theorem candidate_counts : table34.length=9 ∧ table36.length=7 ∧ table46.length=6 :=
  ⟨rfl,rfl,rfl⟩

end CurvedJ3.CellLedger
