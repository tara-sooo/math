import audit.PhysicalDiskWalk

namespace CurvedJ3.AuditRim.Disk
open AuditGap GapMachine GapMasks GapLeafDisk Relation

private theorem filter_count (f : Nat→Nat) (h : Nat) (xs : List Nat) :
    (xs.filter (fun i=>f i==h)).length=(xs.map f).count h := by
  induction xs with
  | nil => rfl
  | cons x xs ih => by_cases e : f x=h <;> simp [e,ih]

private theorem count_color (a : List Nat) (h : Nat) :
    (a.map (·/2)).count h=a.count (2*h)+a.count (2*h+1) := by
  induction a with
  | nil => rfl
  | cons x a ih =>
    simp only [List.map_cons,List.count_cons,ih,beq_iff_eq]
    split_ifs <;> omega

private theorem quota_total {sh : List AuditPort.Shape} {ys : List AuditPort.Occupancy}
    (alloc : List.Forall₂ (fun x y=>∃ t≤x.w,AuditPort.split x t=y) sh ys) (h : Nat) :
    ((sh.map fun z=>z.r+z.v+z.w)[h]?.getD 0)=classQuota (quotas sh ys true) (2*h)+
      classQuota (quotas sh ys true) (2*h+1)+classQuota (quotas sh ys false) (2*h)+
      classQuota (quotas sh ys false) (2*h+1) := by
  induction alloc generalizing h with
  | nil => simp [quotas,classQuota]
  | @cons x y xs ys hx _ ih =>
    obtain ⟨u,le,rfl⟩:=hx
    cases h with
    | zero =>
      change x.r+x.v+x.w=(x.r+u-x.r)+x.r+(x.v+(x.w-u)-x.v)+x.v
      omega
    | succ h =>
      rw [Nat.mul_succ]; exact ih h

/-- Exact multiplicities for the color-walk test from the same two actual
cap accounts and their flat split, covering also absent color numbers. -/
theorem actual_totals (m : Nat) {sh : List AuditPort.Shape} {ys : List AuditPort.Occupancy}
    (a b : List Nat) (alloc : List.Forall₂ (fun x y=>∃ t≤x.w,AuditPort.split x t=y) sh ys)
    (s : Accounts a (quotas sh ys true)) (t : Accounts b (quotas sh ys false)) (h : Nat) :
    (layout m sh ys a b).sizes[h]?.getD 0=(occurrences (layout m sh ys a b) h).length := by
  let L := layout m sh ys a b
  have words : (List.range L.k).map (col L)=((a++b).map (·/2)) := by
    apply List.ext_getElem
    · simp [L,layout]
    · intro i hi _
      have it : i<a.length+b.length := by simpa [L,layout] using hi
      have il : i<((a++b).map (·/2)).length := by simpa using it
      simp only [List.getElem_map,List.getElem_range]
      change (((a++b).map (·/2)).toArray[i]?).getD 0=_
      rw [List.getElem?_toArray,List.getElem?_eq_getElem il]; simp only [Option.getD_some,List.getElem_map]
  change ((sh.map fun z=>z.r+z.v+z.w).toArray[h]?).getD 0=_
  rw [List.getElem?_toArray,quota_total alloc]
  change _=((List.range L.k).filter (fun i=>col L i==h)).length
  rw [filter_count,words,List.map_append,List.count_append,count_color,count_color,s,s,t,t,add_assoc]

#print axioms actual_totals
#print axioms physical_flags
#print axioms numbered_next
#print axioms walks_of_actual
end CurvedJ3.AuditRim.Disk
