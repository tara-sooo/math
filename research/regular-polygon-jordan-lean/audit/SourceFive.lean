import Mathlib.Data.List.Count
import Mathlib.Data.List.Basic

/-! Numbered intervals on the three actual triangle sides. -/
namespace CurvedJ3.AuditGap

/-- Two extra triangle cuts and parity of its uncut longer sides force the
three crossings to exhaust one side, without using any colors. -/
theorem five_source_crosses {ι : Type*} (a b c : List ι) (cr : ι→Bool)
    (a0 : a≠[]) (b0 : b≠[]) (c0 : c≠[]) (five : a.length+b.length+c.length=5)
    (even : ((if a.length=1 then 1 else 0)+(if b.length=1 then 1 else 0)+
      (if c.length=1 then 1 else 0) : Nat)%2=0)
    (uncut : ∀ r∈[a,b,c], r.length=1 → r.countP cr=0)
    (many : 3 ≤ (a++b++c).countP cr) :
    (a++b++c).countP cr=3 ∧ ∃ r∈[a,b,c], r.length=3 ∧ ∀ i∈r, cr i=true := by
  have pa:=List.length_pos_iff_ne_nil.mpr a0
  have pb:=List.length_pos_iff_ne_nil.mpr b0
  have pc:=List.length_pos_iff_ne_nil.mpr c0
  have pattern : (a.length=3 ∧ b.length=1 ∧ c.length=1) ∨
      (b.length=3 ∧ a.length=1 ∧ c.length=1) ∨
      (c.length=3 ∧ a.length=1 ∧ b.length=1) := by
    split_ifs at even <;> omega
  have ua:=uncut a (by simp); have ub:=uncut b (by simp); have uc:=uncut c (by simp)
  have ca : a.countP cr ≤ a.length:=List.countP_le_length
  have cb : b.countP cr ≤ b.length:=List.countP_le_length
  have cc : c.countP cr ≤ c.length:=List.countP_le_length
  simp only [List.countP_append] at many ⊢
  rcases pattern with ⟨e,f,g⟩|⟨e,f,g⟩|⟨e,f,g⟩
  · have u:=ub f;have v:=uc g
    exact ⟨by omega,a,by simp,e,List.countP_eq_length.mp (by omega)⟩
  · have u:=ua f;have v:=uc g
    exact ⟨by omega,b,by simp,e,List.countP_eq_length.mp (by omega)⟩
  · have u:=ua f;have v:=ub g
    exact ⟨by omega,c,by simp,e,List.countP_eq_length.mp (by omega)⟩

/-- Three extra cuts and unsplit parity: either one side is split three
times or each side once. Two split sides can never occur. -/
theorem six_source_shapes {a b c : Nat} (ha : 0<a) (hb : 0<b) (hc : 0<c)
    (total : a+b+c=6)
    (even : ((if a=1 then 1 else 0)+(if b=1 then 1 else 0)+(if c=1 then 1 else 0) : Nat)%2=0) :
    (a=2 ∧ b=2 ∧ c=2) ∨ (a=4 ∧ b=1 ∧ c=1) ∨
      (b=4 ∧ a=1 ∧ c=1) ∨ (c=4 ∧ a=1 ∧ b=1) := by
  split_ifs at even <;> omega

#print axioms five_source_crosses
#print axioms six_source_shapes
end CurvedJ3.AuditGap
