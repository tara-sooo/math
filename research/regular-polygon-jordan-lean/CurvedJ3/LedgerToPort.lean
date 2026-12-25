import CurvedJ3.WeakLedger
import CurvedJ3.SmallLedgers
import audit.Port46
import Mathlib.Data.List.Perm.Basic

/-!
# Connect the arbitrary-order weak ledger to the square--hexagon port check

Only aggregate facts about an actual set of interval pairs remain at this
interface. No matching search, canonical ordering or virtual resource column
is a hypothesis.
-/

namespace CurvedJ3.CellLedger

def toAuditShape (x : ℕ × ℕ × ℕ × ℕ) : AuditPort.Shape :=
  ⟨x.1,x.2.1,x.2.2.1,decide (x.1+x.2.1+x.2.2.1 < x.2.2.2)⟩

def auditShapes (L : List Cell) : List AuditPort.Shape := (L.map shape).map toAuditShape

theorem table46_matches_auditor : table46.map auditShapes = AuditPort.table46 := rfl

private theorem perm_source {xs ys : List AuditPort.Occupancy} (h : xs.Perm ys) :
    AuditPort.source xs = AuditPort.source ys := (h.map _).sum_nat

private theorem perm_target {xs ys : List AuditPort.Occupancy} (h : xs.Perm ys) :
    AuditPort.target xs = AuditPort.target ys := (h.map _).sum_nat

theorem portTest_perm {xs ys : List AuditPort.Occupancy} (h : xs.Perm ys) (c : Nat) :
    AuditPort.portTest xs c = AuditPort.portTest ys c := by
  have he : (AuditPort.eligible xs).Perm (AuditPort.eligible ys) := h.filter _
  unfold AuditPort.portTest
  simp only [perm_source h,perm_target h,perm_source he,perm_target he,he.any_eq,he.all_eq]

theorem no_square_hex_negative_using_ports
    (L : List Cell) (hval : ∀ a ∈ L, WeakValid 4 6 a)
    (hr : total Cell.r L=4) (hv : total Cell.v L=6)
    (hs : total Cell.p L+total Cell.q L=4+4)
    (hn : ∃ a ∈ L, Negative a) {ys : List AuditPort.Occupancy} {c : ℕ}
    (halloc : List.Forall₂ (fun x y => ∃ u ≤ x.w, AuditPort.split x u = y)
      (auditShapes L) ys)
    (hc : c ≤ min (AuditPort.source ys) (AuditPort.target ys))
    (ht : AuditPort.portTest ys c = true) : False := by
  obtain ⟨K,hsh,hvalid,kr,kv,kp,kq⟩ := weak_to_virtual (by decide) (by decide)
    L hval hr hv hs
  obtain ⟨T,hT,hperm⟩ := negative_cases_4_6 K hvalid kr kv kp kq (negative_of_shapes hsh hn)
  have hstd : auditShapes T ∈ AuditPort.table46 := by
    rw [← table46_matches_auditor]
    exact List.mem_map.mpr ⟨T,hT,rfl⟩
  have hh : (auditShapes L).Perm (auditShapes T) := by
    unfold auditShapes
    rw [← hsh]
    exact (hperm.map shape).map toAuditShape
  obtain ⟨zs,hal,hp⟩ := List.perm_comp_forall₂ hh.symm halloc
  exact AuditPort.no_port_46 (c:=c) hstd hal
    (by rw [perm_source hp,perm_target hp]; exact hc)
    (by rw [portTest_perm hp c]; exact ht)

end CurvedJ3.CellLedger
