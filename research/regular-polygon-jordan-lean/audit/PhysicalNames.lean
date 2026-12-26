import audit.NamedReading

/-! The actual component permutation is fixed once for both rims.
Retain both physical readings, their quotas, their sizes and all
admissibility data as a bundle on those literal component names.
No anonymous independently permuted list of equal shapes is reused. -/
namespace CurvedJ3.AuditNamedCaps
open AuditPort AuditGap

private theorem capSum {sh : List Shape} {ys : List Occupancy}
    (h : List.Forall₂ (fun x y=>∃ k≤x.w,split x k=y) sh ys) (left : Bool) :
    (quotas sh ys left).sum=if left then source ys else target ys := by
  induction h with
  | nil => cases left <;> rfl
  | @cons x y xs ys g _ ih =>
    obtain ⟨u,_,rfl⟩ := g
    cases left <;> simpa [quotas,split,source,target,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using ih

structure NamedPair {α : Type*} [DecidableEq α] (cs : List α) (S T : List (α×Bool))
    (f : α→Shape) (shape : List Shape) where
  ns : List α
  perm : ns.Perm cs
  ordered : ns.map f=shape
  alloc : List.Forall₂ (fun x y=>∃ k≤x.w,split x k=y) shape (ns.map (siteOcc S T f))
  a : List Nat
  b : List Nat
  physicalS : a∈readings (S.map (encode ns))
  physicalT : b∈readings (T.map (encode ns))
  sWord : a∈capWords (quotas shape (ns.map (siteOcc S T f)) true)
  tWord : b∈capWords (quotas shape (ns.map (siteOcc S T f)) false)
  canonS : canonical a=true
  canonT : canonical b=true
  sCount : Accounts a (quotas shape (ns.map (siteOcc S T f)) true)
  tCount : Accounts b (quotas shape (ns.map (siteOcc S T f)) false)
  sSize : source (ns.map (siteOcc S T f))=a.length
  tSize : target (ns.map (siteOcc S T f))=b.length

theorem names_from_physical_counts {α : Type*} [DecidableEq α] (cs : List α)
    (S T : List (α×Bool)) (f : α→Shape) {sh : List Shape} (ord : (cs.map f).Perm sh)
    (nd : cs.Nodup) (allS : ∀ z∈S,z.1∈cs) (allT : ∀ z∈T,z.1∈cs)
    (r : ∀ i∈cs,(f i).r=S.count (i,true)) (v : ∀ i∈cs,(f i).v=T.count (i,true))
    (w : ∀ i∈cs,(f i).w=S.count (i,false)+T.count (i,false))
    (tipS : ∃ i,S.head?=some (i,true)) (tipT : ∃ i,T.head?=some (i,true)) :
    Nonempty (NamedPair cs S T f sh) := by
  obtain ⟨ns,perm,ordered,alloc,a,ar,b,br,aw,ac,bw,bc⟩ :=
    choose_both_named_caps cs S T f ord nd allS allT r v w tipS tipT
  let n := perm.nodup_iff.mpr nd
  have as := accounts_actual_sites ns S n (fun x h=>perm.mem_iff.mpr (allS x h)) f (siteOcc S T f)
    true (fun i h=>r i (perm.mem_iff.mp h)) (fun _ _=>rfl)
  have bs := accounts_actual_sites ns T n (fun x h=>perm.mem_iff.mpr (allT x h)) f (siteOcc S T f)
    false (fun i h=>v i (perm.mem_iff.mp h)) (fun _ _=>rfl)
  rw [ordered] at as bs
  let pa := perm_of_reading ar
  let pb := perm_of_reading br
  exact ⟨⟨ns,perm,ordered,alloc,a,b,ar,br,aw,bw,ac,bc,
    fun j=>(pa.count_eq j).symm.trans (as.1 j),fun j=>(pb.count_eq j).symm.trans (bs.1 j),
    (capSum alloc true).symm.trans (as.2.symm.trans pa.length_eq),
    (capSum alloc false).symm.trans (bs.2.symm.trans pb.length_eq)⟩⟩

theorem equal_actual_labels {α : Type*} [DecidableEq α] (ns : List α) {x y : α}
    (hx : x∈ns) (hy : y∈ns) (eq : ns.idxOf x=ns.idxOf y) : x=y := by
  have q := List.getElem?_idxOf hx
  rw [eq,List.getElem?_idxOf hy] at q
  exact Option.some.inj q.symm

theorem neg_at {α : Type*} [DecidableEq α] (ns : List α) (f : α→Shape) (x : α)
    (mem : x∈ns) {m ys a b} :
    (layout m (ns.map f) ys a b).neg[ns.idxOf x]?.getD false=(f x).negative := by
  change (((ns.map f).map Shape.negative).toArray[ns.idxOf x]?).getD false=_
  rw [List.getElem?_toArray,List.getElem?_map,List.getElem?_map,List.getElem?_idxOf mem]
  rfl

#print axioms names_from_physical_counts
#print axioms neg_at
end CurvedJ3.AuditNamedCaps
