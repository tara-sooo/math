import CurvedJ3.LedgerToPort
import audit.Port36

namespace CurvedJ3.CellLedger

theorem table36_matches_auditor : table36.map auditShapes = AuditPort.table36 := rfl

/-- The triangle/hexagon three-way port alternative is independent of the
order chosen for actual complement components. The exceptional occupancy is
therefore returned only up to permutation. -/
theorem short_triangle_hex_using_ports
    (L : List Cell) (hval : ∀ a ∈ L, WeakValid 3 6 a)
    (hr : total Cell.r L=3) (hv : total Cell.v L=6)
    (hs : total Cell.p L+total Cell.q L=4+4)
    (hn : ∃ a ∈ L, Negative a) {ys : List AuditPort.Occupancy} {c : ℕ}
    (halloc : List.Forall₂ (fun x y => ∃ u ≤ x.w, AuditPort.split x u = y)
      (auditShapes L) ys)
    (hc : c ≤ min (AuditPort.source ys) (AuditPort.target ys))
    (ht : AuditPort.portTest ys c = true) (hl : AuditPort.longTest ys c = true) :
    AuditPort.source ys = 4 ∧ c=2 ∨
    AuditPort.source ys = 5 ∧ AuditPort.target ys = 7 ∧ c=3 ∨
    ys.Perm AuditPort.exceptional36 ∧ c=2 := by
  obtain ⟨K,hsh,hvalid,kr,kv,kp,kq⟩ := weak_to_virtual (by decide) (by decide)
    L hval hr hv hs
  obtain ⟨T,hT,hperm⟩ := negative_cases_3_6 K hvalid kr kv kp kq (negative_of_shapes hsh hn)
  have hstd : auditShapes T ∈ AuditPort.table36 := by
    rw [← table36_matches_auditor]
    exact List.mem_map.mpr ⟨T,hT,rfl⟩
  have hh : (auditShapes L).Perm (auditShapes T) := by
    unfold auditShapes
    rw [← hsh]
    exact (hperm.map shape).map toAuditShape
  obtain ⟨zs,hal,hp⟩ := List.perm_comp_forall₂ hh.symm halloc
  have ps : AuditPort.source zs=AuditPort.source ys := (hp.map _).sum_nat
  have pt : AuditPort.target zs=AuditPort.target ys := (hp.map _).sum_nat
  have hr := AuditPort.short_list_36 (c:=c) hstd hal
    (by simpa [ps,pt] using hc) (by simpa only [portTest_perm hp c] using ht)
    (by simpa [AuditPort.longTest,ps] using hl)
  rcases hr with he | he | ⟨he,hc'⟩
  · exact Or.inl (by simpa [ps] using he)
  · exact Or.inr (Or.inl (by simpa [ps,pt] using he))
  · exact Or.inr (Or.inr ⟨he ▸ hp.symm,hc'⟩)

end CurvedJ3.CellLedger
