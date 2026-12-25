import audit.GapBridge
import Mathlib.Data.Real.Basic
import Mathlib.Data.List.Count


/-! When a triangle side is longer than twice the other side, four
source intervals over three positive sides cannot support two cross bands.
This deletes 27/32 candidate word pairs for the triangle--hexagon case
before a large cap census is needed. -/
namespace CurvedJ3.AuditGap

private theorem sum_max {len : Nat→ℝ} {M : ℝ} (xs : List Nat)
    (h : ∀ i∈xs, len i ≤ M) : (xs.map len).sum ≤ (xs.length : ℝ)*M := by
  induction xs with
  | nil => simp
  | cons i xs ih =>
    have a := h i (by simp)
    have b := ih (fun j hj => h j (by simp [hj]))
    simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.cast_add,Nat.cast_one]
    simpa [add_mul,add_comm] using add_le_add a b

private theorem missing {P : Nat→Bool} {len : Nat→ℝ} {M A : ℝ}
    {xs : List Nat} (M0 : 0≤M) (lower : 2*M<A) (n : xs.length≤2)
    (total : (xs.map len).sum=A) (hshort : ∀ i∈xs,P i=true → len i≤M) :
    xs.countP P < xs.length := by
  by_contra ne
  have e : xs.countP P=xs.length := le_antisymm (List.countP_le_length) (by omega)
  have all := List.countP_eq_length.mp e
  have hh := sum_max xs (fun i hi => hshort i hi (all i hi))
  have nh : (xs.length : ℝ)≤2 := Nat.cast_le_ofNat.mpr n
  have t := mul_le_mul_of_nonneg_right nh M0
  exact (not_le_of_gt lower) (total ▸ hh.trans t)

private theorem bit_bound (x y a b : Bool)
    (h : (x != y)=true → a=true ∨ b=true) :
    (if x != y then 1 else 0 : Nat) ≤ (if a then 1 else 0)+(if b then 1 else 0) := by
  cases x <;> cases y <;> cases a <;> cases b <;> simp_all

/-- Counting only, no crossing parity is used. Each crossing injects by
its sole source occurrence into the eligible ends of actual band pairs. -/
private theorem cross_le_ends {src ok : Nat→Bool} (ps : List (Nat×Nat))
    (h : ∀ p∈ps, (src p.1 != src p.2) = true → ok p.1=true ∨ ok p.2=true) :
    ps.countP (fun p => src p.1 != src p.2) ≤ (pairEnds ps).countP ok := by
  induction ps with
  | nil => simp [pairEnds]
  | cons p ps ih =>
    have hh := h p (by simp)
    have tail := ih (fun q hq => h q (by simp [hq]))
    change (p::ps).countP (fun p => src p.1 != src p.2) ≤
      (p.1::p.2::pairEnds ps).countP ok
    have ob := bit_bound (src p.1) (src p.2) (ok p.1) (ok p.2) hh
    simp only [List.countP_cons]
    omega

theorem four_triangle_intervals_cross_at_most_one
    {len : Nat→ℝ} {M A : ℝ} (M0 : 0≤M) (longer : 2*M<A)
    (a b c t : List Nat) (an : a≠[]) (bn : b≠[]) (cn : c≠[])
    (A₁ : (a.map len).sum=A) (A₂ : (b.map len).sum=A) (A₃ : (c.map len).sum=A)
    (four : a.length+b.length+c.length=4)
    (src : Nat→Bool) (ps : List (Nat×Nat))
    (cover : (pairEnds ps).Perm (a++b++c++t))
    (hs : ∀ i∈a++b++c, src i=true) (ht : ∀ i∈t, src i=false ∧ len i≤M)
    (eqLength : ∀ p∈ps, len p.1=len p.2) :
    ps.countP (fun p => src p.1 != src p.2) ≤ 1 := by
  classical
  let ok := fun i => src i && decide (len i≤M)
  have ends {p : Nat×Nat} (hp : p∈ps) (i : Nat) (he : i=p.1 ∨ i=p.2) : i∈a++b++c++t := by
    apply cover.mem_iff.mp
    apply List.mem_flatMap.mpr
    exact ⟨p,hp,by rcases he with rfl|rfl <;> simp⟩
  have small (i : Nat) (h : i∈a++b++c++t) (h' : src i=false) : len i≤M := by
    rcases List.mem_append.mp h with h|h
    · simp [hs i h] at h'
    · exact (ht i h).2
  have hCross : ∀ p∈ps, (src p.1 != src p.2) = true → ok p.1=true ∨ ok p.2=true := by
    intro p hp ne
    have h₁:=ends hp p.1 (Or.inl rfl); have h₂:=ends hp p.2 (Or.inr rfl)
    have he:=eqLength p hp
    cases x : src p.1 <;> cases y : src p.2
    · simp [x,y] at ne
    · right
      have hsmall : len p.2≤M := he ▸ small _ h₁ x
      simp [ok,y,hsmall]
    · left
      have hsmall : len p.1≤M := he.symm ▸ small _ h₂ y
      simp [ok,x,hsmall]
    · simp [x,y] at ne
  have nc := cross_le_ends ps hCross
  have posA := List.length_pos_iff_ne_nil.mpr an
  have posB := List.length_pos_iff_ne_nil.mpr bn
  have posC := List.length_pos_iff_ne_nil.mpr cn
  have sh (i : Nat) (hi : ok i=true) : len i≤M := by exact of_decide_eq_true (Bool.and_eq_true_iff.mp hi).2
  have ac := missing (P:=ok) M0 longer (xs:=a) (by omega) A₁ (fun i _ => sh i)
  have bc := missing (P:=ok) M0 longer (xs:=b) (by omega) A₂ (fun i _ => sh i)
  have cc := missing (P:=ok) M0 longer (xs:=c) (by omega) A₃ (fun i _ => sh i)
  have tn : t.countP ok=0 := List.countP_eq_zero.mpr (fun i hi => by simp [ok,(ht i hi).1])
  rw [cover.countP_eq ok] at nc
  simp only [List.countP_append,tn,Nat.add_zero] at nc
  omega

#print axioms four_triangle_intervals_cross_at_most_one
end CurvedJ3.AuditGap
