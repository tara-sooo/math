import audit.GapBridge
import Mathlib.Data.List.Perm.Basic

/-! The independent search chooses the first remaining numeric occurrence.
An arbitrary unordered physical band list can be reordered to that trace.
It is not necessary for the geometry builder to manufacture the search's
specific ordering or to postulate an involution on unused natural numbers. -/
namespace CurvedJ3.GapPairOrder
open AuditGap

def pairCode (p : Nat×Nat) := (min p.1 p.2,max p.1 p.2)

theorem code_swap (p : Nat×Nat) : pairCode p.swap=pairCode p := by simp [pairCode,Nat.min_comm,Nat.max_comm]

theorem code_same {p q : Nat×Nat} : pairCode p=pairCode q ↔ p=q ∨ p=q.swap := by
  rcases p with ⟨u,v⟩; rcases q with ⟨x,y⟩
  by_cases h:u≤v <;> by_cases e:x≤y <;>
    simp [pairCode,Nat.min_def,Nat.max_def,h,e,Prod.mk.injEq] <;> omega

private theorem remove_actual {i} (xs : List Nat) (h : i∈xs) : (i,xs.erase i)∈removals xs := by
  induction xs with
  | nil => simp at h
  | cons a xs ih =>
    by_cases e:a=i
    · subst a; simp [removals]
    · have h' : i∈xs := by simpa [Ne.symm e] using h
      refine List.mem_cons.mpr (Or.inr (List.mem_map.mpr ⟨(i,xs.erase i),ih h',?_⟩))
      simp [e]

private theorem extract {x : Nat} {P : List (Nat×Nat)} (hx : x∈pairEnds P) :
    ∃ p∈P, ∃ y, pairCode (x,y)=pairCode p ∧
    ((x,y)=p ∨ (y,x)=p) ∧ (x::y::pairEnds (P.erase p)).Perm (pairEnds P) := by
  obtain ⟨p,hp,h⟩:=List.mem_flatMap.mp hx
  rcases p with ⟨u,v⟩
  have wp := (List.perm_cons_erase hp).symm.flatMap_right (fun z => [z.1,z.2])
  change (u::v::pairEnds (P.erase (u,v))).Perm (pairEnds P) at wp
  rcases List.mem_cons.mp h with hx|hx
  · subst x; exact ⟨_,hp,v,rfl,Or.inl rfl,wp⟩
  · have hx' : x=v := by simpa using hx
    subst x
    exact ⟨_,hp,u,code_swap (u,v),Or.inr rfl,(List.Perm.swap _ _ _).trans wp⟩

/-- Completeness with *the same physical bands*, up to permuting bands and
reversing their two ends individually. -/
theorem trace_in_physical_order (L : Layout) (xs : List Nat) (P acc : List (Nat×Nat))
    (cover : (pairEnds P).Perm xs)
    (keys : ∀ p∈P,L.keys[p.1]?.getD 0=L.keys[p.2]?.getD 0) :
    ∃ qs, Trace L xs acc (qs++acc) ∧ (qs.map pairCode).Perm (P.map pairCode) := by
  cases xs with
  | nil =>
    have pn : P=[] := by
      cases P with
      | nil => rfl
      | cons p ps => simp [pairEnds] at cover
    subst P; exact ⟨[],.done _,.refl _⟩
  | cons x xs =>
    have hx : x∈pairEnds P := cover.mem_iff.2 (by simp)
    obtain ⟨p,hp,y,ck,sides,pull⟩ := extract hx
    have rest := (pull.trans cover).cons_inv
    have hy : y∈xs := rest.mem_iff.1 (by simp)
    have perm : (pairEnds (P.erase p)).Perm (xs.erase y) :=
      (rest.trans (List.perm_cons_erase hy)).cons_inv
    have key : L.keys[x]?.getD 0=L.keys[y]?.getD 0 := by
      rcases sides with e|e <;> subst p
      · exact keys _ hp
      · exact (keys _ hp).symm
    obtain ⟨zs,t,hq⟩ := trace_in_physical_order L (xs.erase y) (P.erase p) ((x,y)::acc)
      perm (fun q hq => keys q (List.mem_of_mem_erase hq))
    refine ⟨zs++[(x,y)],?_,?_⟩
    · simpa [List.append_assoc] using Trace.step (remove_actual xs hy) key t
    · have hp' := (List.perm_cons_erase hp).map pairCode
      have h' := hq.cons (pairCode p)
      simpa [ck] using (List.perm_append_comm (l₁:=zs.map pairCode) (l₂:=[pairCode (x,y)])).trans
        (by simpa [ck] using h'.trans hp'.symm)
termination_by xs.length
decreasing_by
  subst_vars
  exact Nat.lt_succ_of_le List.length_erase_le

theorem transfer_mem {xs ys : List (Nat×Nat)} (h : (xs.map pairCode).Perm (ys.map pairCode))
    {p : Nat×Nat} (hp : p∈xs) : p∈ys ∨ p.swap∈ys := by
  obtain ⟨q,hq,e⟩ := List.mem_map.mp (h.mem_iff.1 (List.mem_map_of_mem hp))
  rcases code_same.1 e with e|e
  · exact Or.inl (e ▸ hq)
  · exact Or.inr (e ▸ hq)
end CurvedJ3.GapPairOrder
