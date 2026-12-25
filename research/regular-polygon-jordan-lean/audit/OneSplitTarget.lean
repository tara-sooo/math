import audit.FlatMass
import Mathlib.Data.List.Basic

/-! One split target side. This elementary physical argument applies equally
to 3,4 and 3,6, independent of the colors or of the cap reading. -/
namespace CurvedJ3.AuditGap
variable {G : Type*} [AddCommMonoid G] [PartialOrder G]

omit [AddCommMonoid G] in
/-- The two proper target intervals must either both cross or neither does.
A leftover target interval cannot pair with itself or any full target side. -/
theorem proper_parts_share_cross {ι : Type*} (cross : ι → Prop)
    (len : ι → G) (u v : ι) (M : G) (hu : len u < M) (hv : len v < M)
    (full : ∀ i, i ≠ u → i ≠ v → len i=M)
    (paired : ∀ i, ¬cross i → ∃ j, j≠i ∧ ¬cross j ∧ len i=len j) :
    cross u ↔ cross v := by
  constructor
  · intro cu
    by_contra cv
    obtain ⟨j,nj,nc,eq⟩ := paired v cv
    have nju : j≠u := by rintro rfl; exact nc cu
    exact (ne_of_lt hv) (eq.trans (full j nju nj))
  · intro cv
    by_contra cu
    obtain ⟨j,nj,nc,eq⟩ := paired u cu
    have njv : j≠v := by rintro rfl; exact nc cv
    exact (ne_of_lt hu) (eq.trans (full j nj njv))

/-- Suppose one complete source side is carried by three different crossing
target intervals, and all target intervals except the two forming one full
target side are whole. Their total must be two or three target side lengths. -/
theorem three_cross_one_flat {ι : Type*} (xs : List ι) (n : xs.length=3) (nd : xs.Nodup)
    (len : ι → G) (u v : ι) (ne : u≠v) (A M : G) (mass : (xs.map len).sum=A)
    (parts : len u+len v=M) (hu : len u<M) (hv : len v<M)
    (full : ∀ i, i≠u → i≠v → len i=M)
    (paired : ∀ i, i∉xs → ∃ j, j≠i ∧ j∉xs ∧ len i=len j) :
    A=M+M ∨ A=M+(M+M) := by
  classical
  have sync := proper_parts_share_cross (fun i => i∈xs) len u v M hu hv full paired
  by_cases visible : u∈xs
  · left
    have vv : v∈xs.erase u := (List.mem_erase_of_ne ne.symm).mpr (sync.mp visible)
    have order := (List.perm_cons_erase visible).trans ((List.perm_cons_erase vv).cons u)
    have k1 : ((xs.erase u).erase v).length=1 := by
      have h := order.length_eq
      simp only [List.length_cons] at h
      omega
    obtain ⟨k,hk⟩:=List.length_eq_one_iff.mp k1
    rw [hk] at order
    have nk := order.nodup_iff.mp nd
    have hku : k≠u := by intro e; subst k; simp at nk
    have hkv : k≠v := by intro e; subst k; simp at nk
    have eq := (order.map len).sum_eq
    rw [mass] at eq
    simpa [full k hku hkv,←add_assoc,parts] using eq
  · right
    have other : v∉xs := fun h => visible (sync.mpr h)
    have all : xs.map len=List.replicate xs.length M := List.map_eq_replicate_iff.mpr
      (fun i hi => full i (fun e => visible (e ▸ hi)) (fun e => other (e ▸ hi)))
    rw [←mass,all,n]
    simp

#print axioms proper_parts_share_cross
#print axioms three_cross_one_flat
end CurvedJ3.AuditGap
