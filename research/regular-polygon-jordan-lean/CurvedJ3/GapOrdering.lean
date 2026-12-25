import CurvedJ3.WeakClassification
import CurvedJ3.LedgerToPort36
import audit.GapChecker
import Mathlib.Data.List.NodupEquivFin

/-! Pass the actual labels, not only their indistinguishable signatures,
through the order chosen by the audit tables. Equal rows remain separate
occurrences, so cut and adjacency information is not lost by sorting. -/
namespace CurvedJ3.GapOrdering
open CellLedger

theorem table34_matches_auditor : table34.map auditShapes = AuditGap.table34 := rfl

private theorem map_graph {α β : Type*} (f : α→β) (ks : List α) :
    List.Forall₂ (fun x y => x=f y) (ks.map f) ks := by
  induction ks with
  | nil => exact .nil
  | cons k ks ih => exact .cons rfl ih

private theorem graph_map {α β : Type*} {f : α→β} {ys : List β} {ks : List α}
    (h : List.Forall₂ (fun x y => x=f y) ys ks) : ks.map f=ys := by
  induction h with
  | nil => rfl
  | cons h _ ih => simp [ih,h]

/-- If some colours have identical local signatures, their physical bands
are still retained because the new list is a permutation of actual labels. -/
theorem align {α β : Type*} {f : α→β} {xs : List α} {ys : List β}
    (h : (xs.map f).Perm ys) : ∃ (ks : List α), ks.Perm xs ∧ ks.map f=ys := by
  obtain ⟨ks,hg,hp⟩ := List.perm_comp_forall₂ h.symm (map_graph f xs)
  exact ⟨ks,hp,graph_map hg⟩

theorem real_labels_in_table_order {α : Type*} (cs : List α) (row : α→Cell)
    {m n b : ℕ} (hm : 3≤m) (hmn : m<n) (hb : b=2 ∨ b=4)
    (hv : ∀ a∈cs.map row, WeakValid m n a)
    (hr : total Cell.r (cs.map row)=m) (ht : total Cell.v (cs.map row)=n)
    (hs : total Cell.p (cs.map row)+total Cell.q (cs.map row)=b+b)
    (hn : ∃ a∈cs.map row, Negative a) :
    ∃ T∈candidateLedgers m n, ∃ (ks : List α), ks.Perm cs ∧
      ks.map (fun x => toAuditShape (shape (row x)))=auditShapes T := by
  obtain ⟨_,T,hT,hperm⟩ := weak_negative_classification hm hmn hb (cs.map row) hv hr ht hs hn
  have hp : (cs.map (fun x => toAuditShape (shape (row x)))).Perm (auditShapes T) := by
    simpa [auditShapes,List.map_map,Function.comp_def] using hperm.map toAuditShape
  exact ⟨T,hT,align hp⟩

/-- Distinct physical labels are assigned distinct numeral colors even
if their four aggregate counts happen to agree. -/
theorem colorNumber_injective {α : Type*} [DecidableEq α] (ks : List α) {i j : α}
    (hi : i∈ks) (hj : j∈ks) (h : ks.idxOf i=ks.idxOf j) : i=j := by
  have a : ks[ks.idxOf i]?=some i := List.getElem?_idxOf hi
  have b : ks[ks.idxOf j]?=some j := List.getElem?_idxOf hj
  rw [h,b] at a
  exact Option.some.inj a.symm

end CurvedJ3.GapOrdering
