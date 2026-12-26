import audit.PhysicalCircle
import Mathlib.Data.Finset.Dedup

/-! Number the two genuine occurrences of *each actual band*, using the
current physical rim readings. There is no quotient by equal colors, equal
lengths or coincident endpoint positions. -/
namespace CurvedJ3.AuditRim
open AuditGap

variable {B : Type*} {m n : Nat}

def capSplit (tag : B × Bool → Bool) :
    (B × Bool) ≃ {z // tag z=false} ⊕ {z // tag z=true} where
  toFun z := if h : tag z=true then .inr ⟨z,h⟩ else .inl ⟨z,Bool.eq_false_iff.mpr h⟩
  invFun := Sum.elim Subtype.val Subtype.val
  left_inv z := by dsimp; split <;> rfl
  right_inv z := by
    rcases z with ⟨q,h⟩|⟨q,h⟩ <;> simp [h]

def number (tag : B × Bool → Bool) (s : Fin m ≃ {z // tag z=false})
    (t : Fin n ≃ {z // tag z=true}) : (B × Bool) ≃ Fin (m+n) :=
  (capSplit tag).trans ((Equiv.sumCongr s.symm t.symm).trans finSumFinEquiv)

theorem number_source (tag : B × Bool → Bool) (s : Fin m ≃ {z // tag z=false})
    (t : Fin n ≃ {z // tag z=true}) (z : B × Bool) :
    ((number tag s t z).val<m) ↔ tag z=false := by
  cases h : tag z
  · simp [number,capSplit,h]
  · simp [number,capSplit,h]

def flagsOf (bs : List B) := bs.flatMap (fun b => [(b,false),(b,true)])

private theorem mem_flags (bs : List B) (z : B×Bool) :
    z ∈ flagsOf bs ↔ z.1∈bs := by
  rcases z with ⟨b,e⟩
  cases e <;> simp [flagsOf,eq_comm]

private theorem nodup_flags (bs : List B) (h : bs.Nodup) : (flagsOf bs).Nodup := by
  induction bs with
  | nil => simp [flagsOf]
  | cons b bs ih =>
    obtain ⟨fresh,ne⟩ := List.nodup_cons.mp h
    change ((b,false)::(b,true)::flagsOf bs).Nodup
    simp [mem_flags,fresh,ih ne]

def numberedPairs {N : Nat} (e : (B×Bool) ≃ Fin N) (bs : List B) : List (Nat×Nat) :=
  bs.map (fun b => ((e (b,false)).val,(e (b,true)).val))

theorem numbered_ends {N : Nat} (e : (B×Bool) ≃ Fin N) (bs : List B) :
    pairEnds (numberedPairs e bs) = (flagsOf bs).map (fun z=>(e z).val) := by
  induction bs with
  | nil => rfl
  | cons b bs h =>
    change (e (b,false)).val::(e (b,true)).val::pairEnds (numberedPairs e bs) =
      (e (b,false)).val::(e (b,true)).val::(flagsOf bs).map (fun z=> (e z).val)
    rw [h]

theorem cover {N : Nat} (e : (B×Bool) ≃ Fin N) (bs : List B)
    (nd : bs.Nodup) (every : ∀ b,b∈bs) :
    (pairEnds (numberedPairs e bs)).Perm (List.range N) := by
  rw [numbered_ends]
  have inj : Function.Injective (fun z : B×Bool=>(e z).val) := Fin.val_injective.comp e.injective
  apply (List.perm_ext_iff_of_nodup ((nodup_flags bs nd).map inj) List.nodup_range).2
  intro j
  constructor
  · intro h
    obtain ⟨z,_,rfl⟩ := List.mem_map.mp h
    exact List.mem_range.mpr (e z).isLt
  · intro h
    let i : Fin N := ⟨j,List.mem_range.mp h⟩
    exact List.mem_map.mpr ⟨e.symm i,(mem_flags _ _).mpr (every _),congrArg Fin.val (e.apply_symm_apply i)⟩

def numberLen {N : Nat} (e : (B×Bool) ≃ Fin N) (ell : B→ℝ) (j : Nat) : ℝ :=
  if h : j<N then ell (e.symm ⟨j,h⟩).1 else 0

@[simp] theorem original_length {N : Nat} (e : (B×Bool) ≃ Fin N) (ell : B→ℝ) (z : B×Bool) :
    numberLen e ell (e z).val = ell z.1 := by
  simp [numberLen,(e z).isLt]

theorem paired_length {N : Nat} (e : (B×Bool) ≃ Fin N) (ell : B→ℝ) (bs : List B)
    {j k : Nat} (h : (j,k)∈numberedPairs e bs) : numberLen e ell j=numberLen e ell k := by
  obtain ⟨b,_,eq⟩ := List.mem_map.mp h
  cases eq
  simp

theorem count_cross (tag : B×Bool→Bool) (s : Fin m ≃ {z // tag z=false})
    (t : Fin n ≃ {z // tag z=true}) (bs : List B) :
    (numberedPairs (number tag s t) bs).countP (fun p => (p.1<m)!=(p.2<m)) =
    bs.countP (fun b => tag (b,false)!=tag (b,true)) := by
  have cmp (b : B) : (((number tag s t (b,false)).val<m)!=
      ((number tag s t (b,true)).val<m))=(tag (b,false)!=tag (b,true)) := by
    by_cases p : tag (b,false)=false <;> by_cases q : tag (b,true)=false <;>
      simp_all [number_source]
  simp [numberedPairs,List.countP_map,Function.comp_def,cmp]

#print axioms number_source
#print axioms cover
#print axioms paired_length
#print axioms count_cross
end CurvedJ3.AuditRim
