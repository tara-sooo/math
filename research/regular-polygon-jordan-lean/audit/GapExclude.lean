import audit.GapCensus

/-! Each numerical sheet proves this implication, with the actual caps and their
canonical readings left universally quantified. Neither a JavaScript run nor
a reflection-oracle declaration occurs in the Lean statement. -/
namespace CurvedJ3.AuditGap
open AuditPort

def Excludes (sh : List Shape) (ys : List Occupancy) : Prop :=
  ∀ {a b : List Nat}, allowed ys=true →
    a∈capWords (quotas sh ys true) → b∈capWords (quotas sh ys false) →
    canonical a=true → canonical b=true → signature true a=signature false b →
    joinedTest 3 sh ys a b = true → False

theorem exclude_banned {sh : List Shape} {ys : List Occupancy} (hn : allowed ys=false) :
    Excludes sh ys := by intro a b ht; rw [hn] at ht; contradiction

theorem excluded_left {sh : List Shape} {ys : List Occupancy} {d e : Nat}
    {us vs : List (List Nat)} {keys : List Nat}
    (hd : d ≤ (quotas sh ys true).sum-1) (he : e ≤ (quotas sh ys false).sum-1)
    (hu : census true (quotas sh ys true) d none = us)
    (hk : us.all (fun w => keys.contains (signature true w)) = true)
    (hv : census false (quotas sh ys false) e (some keys) = vs)
    (hn : (pairList us vs).any (fun p => joinedTest 3 sh ys p.1 p.2)=false) :
    Excludes sh ys := by
  intro a b _ ha hb ca cb sab ja
  have u : a∈us := hu ▸ census_mem hd ha ca (by rfl)
  have k := List.all_eq_true.mp hk a u
  have v : b∈vs := hv ▸ census_mem he hb cb (by simpa [takeSig,←sab] using k)
  have h : (pairList us vs).any (fun p => joinedTest 3 sh ys p.1 p.2)=true := List.any_eq_true.mpr ⟨(a,b),pairList_mem u v sab,ja⟩
  exact Bool.false_ne_true (hn.symm.trans h)

theorem excluded_right {sh : List Shape} {ys : List Occupancy} {d e : Nat}
    {us vs : List (List Nat)} {keys : List Nat}
    (hd : d ≤ (quotas sh ys true).sum-1) (he : e ≤ (quotas sh ys false).sum-1)
    (hv : census false (quotas sh ys false) e none = vs)
    (hk : vs.all (fun w => keys.contains (signature false w)) = true)
    (hu : census true (quotas sh ys true) d (some keys) = us)
    (hn : (pairList us vs).any (fun p => joinedTest 3 sh ys p.1 p.2)=false) :
    Excludes sh ys := by
  intro a b _ ha hb ca cb sab ja
  have v : b∈vs := hv ▸ census_mem he hb cb (by rfl)
  have k := List.all_eq_true.mp hk b v
  have u : a∈us := hu ▸ census_mem hd ha ca (by simpa [takeSig,sab] using k)
  have h : (pairList us vs).any (fun p => joinedTest 3 sh ys p.1 p.2)=true := List.any_eq_true.mpr ⟨(a,b),pairList_mem u v sab,ja⟩
  exact Bool.false_ne_true (hn.symm.trans h)

theorem contradict_real {sh : List Shape} {ys : List Occupancy}
    {a b : List Nat} {ps : List (Nat×Nat)} (excluded : Excludes sh ys)
    (ok : allowed ys=true)
    (ha : a∈capWords (quotas sh ys true)) (hb : b∈capWords (quotas sh ys false))
    (ca : canonical a=true) (cb : canonical b=true)
    (ht : Trace (strongLayout 3 sh ys a b) (List.range (a.length+b.length)) [] ps)
    (hl : leaf (layout 3 sh ys a b) ps=true) : False :=
  excluded ok ha hb ca cb (signature_of_trace ht) (joined_of_trace ht hl)

#print axioms excluded_left
#print axioms contradict_real
end CurvedJ3.AuditGap
