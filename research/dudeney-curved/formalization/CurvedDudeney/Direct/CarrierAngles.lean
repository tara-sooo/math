import CurvedDudeney.Direct.CarrierGerms

/-!
At an interior triple there is room for at most one straight-through
owner. All angles are taken in one sector family at one small radius.
-/

set_option autoImplicit false
noncomputable section
namespace CurvedDudeney.Direct.Carrier
open Set Beta Filter Topology
open scoped Classical
variable {D : Three} {I : Incidence D} {F : Skeleton I}

private theorem det_zero (f : ℝ →ᵃ[ℝ] Plane) (s : ℝ) {p q : Plane}
    (hp : p ∈ range f) (hq : q ∈ range f) :
    (p 0 - f s 0) * (q 1 - f s 1) - (p 1 - f s 1) * (q 0 - f s 0) = 0 := by
  obtain ⟨t, rfl⟩ := hp
  obtain ⟨u, rfl⟩ := hq
  have coord (v : ℝ) (j : Fin 2) : f v j = (1 - v) * f 0 j + v * f 1 j := by
    have h := f.apply_lineMap (0 : ℝ) 1 v
    rw [AffineMap.lineMap_apply_ring', sub_zero, mul_one, add_zero,
      AffineMap.lineMap_apply_module] at h
    exact congrArg (fun z : Plane => z j) h
  rw [coord t 0, coord t 1, coord u 0, coord u 1, coord s 0, coord s 1]
  ring

/-- The same radius bound works for every choice of sector at this point. -/
theorem straight_angle (J : IncidenceGeometry I) (x : Pt F) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ r < ε, ∀ S : LocalSector D (phase x.label) (loc x) (owner x.label) r,
      S.angle = Real.pi := by
  obtain ⟨ε, pos, sub⟩ := Metric.mem_nhds_iff.mp (straight_boundary J x)
  refine ⟨ε, pos, ?_⟩
  intro r hr S
  have onLine (a : Arc) (ha : a.start = loc x)
      (hb : a.carrier ⊆ frontier (D.placed (phase x.label) (owner x.label)))
      (E : FirstExit a r) : E.point ∈ range (chart x.label) := by
    have small : E.point ∈ Metric.ball (loc x) ε := Metric.mem_ball.mpr (by
      rw [← ha, FirstExit.point, E.distance]; exact hr)
    exact sub small (hb ⟨E.parameter, rfl⟩)
  have zero := det_zero (chart x.label) x.pos
    (onLine _ S.germs.outgoingStart S.germs.outgoingBoundary S.outgoingExit)
    (onLine _ S.germs.incomingStart S.germs.incomingBoundary S.incomingExit)
  have sin0 := (mul_eq_zero.mp (S.sine.symm.trans zero)).resolve_left
    (pow_ne_zero 2 S.incomingExit.radius_pos.ne')
  rcases lt_trichotomy S.angle Real.pi with h | h | h
  · exact False.elim ((Real.sin_pos_of_pos_of_lt_pi S.positive h).ne' sin0)
  · exact h
  · have pos' := Real.sin_pos_of_pos_of_lt_pi (sub_pos.mpr h)
      (show S.angle - Real.pi < Real.pi by linarith [S.lessFull])
    simp [Real.sin_sub, sin0] at pos'

private theorem one_flat {c : Placement} {z : Plane} {r : ℝ}
    (ht : InteriorTriple D c z) (R : SectorFamily D c z r)
    (i j : {i // i ∈ actualOwners D c z})
    (hi : (R.sector i).angle = Real.pi) (hj : (R.sector j).angle = Real.pi) :
    i = j := by
  by_contra ne
  let A := (actualOwners D c z).attach
  have ii : i ∈ A := Finset.mem_attach _ _
  have jj : j ∈ A.erase i := Finset.mem_erase.mpr ⟨Ne.symm ne, Finset.mem_attach _ _⟩
  have rest : ((A.erase i).erase j).Nonempty := by
    rw [← Finset.card_pos, Finset.card_erase_of_mem jj, Finset.card_erase_of_mem ii]
    simp [A, ht.2]
  have pos := Finset.sum_pos (fun k _ => (R.sector k).positive) rest
  have sum := R.sumAngles
  unfold outerSectorAngle at sum
  rw [if_pos ht.1, ← Finset.sum_erase_add _ _ ii, ← Finset.sum_erase_add _ _ jj, hi, hj] at sum
  linarith

theorem triple_owner (J : IncidenceGeometry I) (x y : Pt F)
    (side : phase x.label = phase y.label) (site : loc x = loc y)
    (ht : InteriorTriple D (phase x.label) (loc x)) :
    owner x.label = owner y.label := by
  obtain ⟨ρ, pos, get⟩ := J.sectors _ _ ⟨_, loc_owner x⟩
  obtain ⟨ε, he, hx⟩ := straight_angle J x
  obtain ⟨δ, hd, hy⟩ := straight_angle J y
  have oy := loc_owner y
  rw [← side, ← site] at hy oy
  have hp := lt_min pos (lt_min he hd)
  obtain ⟨hρ, hε, hδ⟩ := (show ∀ {r : ℝ}, r < min ρ (min ε δ) → r < ρ ∧ r < ε ∧ r < δ
    by simp) (half_lt_self hp)
  obtain ⟨R⟩ := get _ (half_pos hp) hρ
  exact congrArg Subtype.val (one_flat ht R ⟨_, loc_owner x⟩ ⟨_, oy⟩ (hx _ hε _) (hy _ hδ _))

end CurvedDudeney.Direct.Carrier
