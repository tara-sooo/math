import CurvedJ3.GapLeaf
import Mathlib.Algebra.BigOperators.Group.List.Basic
import CurvedJ3.GapPairOrder
import audit.GapFast

/-! Search reordering changes no physical fact used to justify the frozen
leaf. Consequently actual unordered bands, given only as a list covering
all interval occurrences, imply BOTH numerical guards of the fast census;
there is no `Trace`, `leaf`, global mate function, or prescribed band order
among the premises. -/
namespace CurvedJ3.GapReordered
open AuditGap GapMachine GapMasks GapGeometry GapLeafDisk GapLeafRows GapPairOrder

private theorem edge_swap {i j x y} : swapEdge i j x y → swapEdge j i x y := fun h => h.symm
private theorem allowed_swap {L p x y} : GapMasks.allowed L p x y → GapMasks.allowed L p.swap x y := by
  rintro (⟨e,h⟩|⟨e,h⟩|⟨e,h⟩|⟨e,h⟩)
  · exact Or.inl ⟨e.symm,edge_swap h⟩
  · exact Or.inr (Or.inr (Or.inl ⟨e.symm,edge_swap h⟩))
  · exact Or.inr (Or.inl ⟨e.symm,edge_swap h⟩)
  · exact Or.inr (Or.inr (Or.inr ⟨e.symm,edge_swap h⟩))

private theorem valid_swap {L p} (h : ValidPair L p) : ValidPair L p.swap :=
  ⟨h.b,h.a,h.sb,h.sa,h.rb₀,h.ra₀,h.rb,h.ra⟩

private theorem transport {P Q : List (Nat×Nat)} (h : (P.map pairCode).Perm (Q.map pairCode))
    {X : Nat×Nat → Prop} (swap : ∀ p, X p → X p.swap) (all : ∀ p∈P,X p) : ∀ q∈Q,X q := by
  intro q hq
  rcases transfer_mem h.symm hq with qP|sqP
  · exact all q qP
  · simpa using swap q.swap (all _ sqP)

private theorem walk_swap {L : Layout} {P Q : List (Nat×Nat)} (h : (P.map pairCode).Perm (Q.map pairCode))
    (w : DiskWalks L P) : DiskWalks L Q := by
  refine ⟨w.total,?_⟩
  intro i j hi hj hc hn
  apply Relation.ReflTransGen.mono _ _ _ (w.walk _ _ hi hj hc hn)
  rintro x y ⟨p,hp,allowed⟩
  rcases transfer_mem h hp with q|q
  · exact ⟨_,q,allowed⟩
  · exact ⟨_,q,allowed_swap allowed⟩

private theorem meet_transfer {P Q : List (Nat×Nat)} (h : (P.map pairCode).Perm (Q.map pairCode))
    {rw u v} (hm : meets rw P u v) : meets rw Q u v := by
  obtain ⟨i,j,p,x⟩:=hm
  rcases transfer_mem h p with q|q
  · exact ⟨i,j,q,x⟩
  · refine ⟨j,i,q,?_⟩
    rcases x with ⟨a,b⟩|⟨a,b⟩
    · exact Or.inr ⟨b,a⟩
    · exact Or.inl ⟨b,a⟩

private theorem side_values (rw : Nat→Nat) (len : Nat→ℝ) (u : Nat) (ps : List (Nat×Nat)) :
    sideMass rw len u ps = ((pairEnds ps).map fun i => if rw i=u then len i else 0).sum := by
  induction ps with
  | nil => rfl
  | cons p ps ih => rcases p with ⟨i,j⟩; simp [sideMass,pairEnds,ih,add_assoc]

private def length_transfer {L : Layout} {P Q : List (Nat×Nat)}
    (h : (P.map pairCode).Perm (Q.map pairCode)) (he : (pairEnds Q).Perm (pairEnds P))
    (H : Lengths L P) : Lengths L Q := by
  have eqMass (u : Nat) : sideMass (row L) H.len u Q = sideMass (row L) H.len u P := by
    rw [side_values,side_values]; exact (he.map _).sum_eq
  refine ⟨H.len,H.A,H.B,H.neOne,H.neTwo,?_,?_,?_⟩
  · intro i j e
    exact transport h (X:=fun p => H.len p.1=H.len p.2) (fun _ z => z.symm) (fun p hm => H.paired p.1 p.2 hm) (i,j) e
  · intro u hu hmu; rw [eqMass]; exact H.source _ hu hmu
  · rintro v hv ⟨t,ht⟩; rw [eqMass]; exact H.target _ hv ⟨t,meet_transfer h.symm ht⟩

/-- Conditional only on actual band colours and lengths, not on any solver,
canonical physical pairing order or trace. -/
theorem fast_of_actual_pairs {m : Nat} {sh : List AuditPort.Shape} {ys : List AuditPort.Occupancy}
    {a b : List Nat} {P : List (Nat×Nat)} (cover : (pairEnds P).Perm (List.range (a.length+b.length)))
    (keys : ∀ p∈P,(strongLayout m sh ys a b).keys[p.1]?.getD 0=(strongLayout m sh ys a b).keys[p.2]?.getD 0)
    (cap : (∀ p∈P,p.1<a.length ↔ p.2<a.length) → (layout m sh ys a b).bothNeg=true)
    (bounded : ∀ p∈P,ValidPair (layout m sh ys a b) p) (walks : DiskWalks (layout m sh ys a b) P)
    (lengths : Lengths (layout m sh ys a b) P) : signature true a = signature false b ∧ joinedTest m sh ys a b=true := by
  let S := strongLayout m sh ys a b
  obtain ⟨qs,tt,perm⟩:=trace_in_physical_order S (List.range (a.length+b.length)) P [] cover keys
  simp only [List.append_nil] at tt
  obtain ⟨fresh,e,peq⟩ := trace_uses_each tt
  simp only [List.append_nil] at e
  have endPerm : (pairEnds qs).Perm (pairEnds P) := e ▸ peq.trans cover.symm
  have capped : (∀ p∈qs, p.1<a.length ↔ p.2<a.length) → (layout m sh ys a b).bothNeg=true := by
    intro h; apply cap; exact transport perm (X:=fun p => p.1<a.length ↔ p.2<a.length) (fun _ z => z.symm) h
  have good := GapLeaf.leaf_true_of_geometry capped (transport perm.symm (fun _ => valid_swap) bounded)
    (walk_swap perm.symm walks) (length_transfer perm.symm endPerm lengths)
  exact ⟨signature_of_trace tt,joined_of_trace tt good⟩
end CurvedJ3.GapReordered
