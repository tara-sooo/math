import CurvedDudeney.Direct.SquareCorner

/-!
At the first exterior endpoint after leaving a square tip, the incoming
backward extension cannot be inside the polygon. This fixes the parity
of that step. A leg returning to the square must therefore pass through
a triangle junction, with a perpendicular arm still present there.
-/
set_option autoImplicit false
noncomputable section
namespace CurvedDudeney.Direct.Carrier
open Set Beta ExteriorGap Filter Topology
open scoped Classical
variable {D : Three} {I : Incidence D} {F : Skeleton I}
  {J : IncidenceGeometry I} {S : SkeletonCertificate F}
  {u v a : Occ F} {s : ℝ} {k : ℕ} {f : ℝ → Plane}

theorem Trace.exterior_end (tr : Trace J S u s k a f) (outer : a ∈ (layout F).outer) :
    f 0 ∈ frontier (outerRegion (phase a)) := by
  have sub : Ioo 0 (len u.2) ⊆ f ⁻¹' frontier (outerRegion (phase a)) := by
    intro r hr
    obtain ⟨x, _, _, lab, eq⟩ := tr.follows r hr
    have mem := loc_mem (run (system J S).matching.step k x)
    rw [lab, eq] at mem
    exact (outer_iff _).mp outer mem
  have cl := closure_minimal sub (isClosed_frontier.preimage tr.metric.continuous)
  rw [closure_Ioo (pos _).ne] at cl
  exact cl (left_mem_Icc.mpr (pos _).le)

theorem Trace.interior_end (tr : Trace J S u s k a f) {i : Fin 3}
    (corner : RightCorner (D.placed (phase a) i) false f) :
    f 0 ∈ interior (outerRegion (phase a)) := by
  obtain ⟨r, sample, hr⟩ := (corner.and (eventually_mem_set.mpr (Ioo_mem_nhdsGT (pos u.2)))).exists
  have neg := interior_mono (Alpha.placedSubset D _ i) (sample.inside rfl)
  have hit := tr.boundary r (Ioo_subset_Icc_self hr)
  have pos := closure_mono (Alpha.placedSubset D _ _) hit.1
  apply (Alpha.outerRegion_convex _).openSegment_interior_closure_subset_interior neg pos
  let l := tr.metric.affineIsometryOfStrictConvexSpace.toAffineMap
  change l 0 ∈ openSegment ℝ (l (-r)) (l r)
  rw [← image_openSegment, openSegment_eq_Ioo (neg_lt_self hr.1)]
  exact ⟨0, ⟨neg_lt_zero.mpr hr.1, hr.1⟩, rfl⟩

/-- The incoming owner i and the outgoing owner j share a straight arm
inside the triangle. Only the incoming owner is known to have a right
angle at this point. -/
structure Arrival (D : Three) (L : ℝ) (j : Fin 3) (f : ℝ → Plane) : Prop where
  exterior : f 0 ∈ frontier triangle
  inside : ∀ r ∈ Ioo 0 L, f r ∈ interior triangle
  incoming : ∃ i, ContactPair D .source (f 0) i j ∧
    RightCorner (D.placed .source i) true f ∧
    ∀ r ∈ Icc 0 L, f r ∈ frontier (D.placed .source i)

theorem corner_arrival {G : Finset (Band (Occ F))} {i j : Fin 4}
    (two : (J.junctions .target).card = 2)
    (leg : (system J S).straight.Leg ((layout F).lines.whole u) ((layout F).lines.whole v))
    (hu : WholeSide G i u) (hv : WholeSide G j v) (hs : s = 0 ∨ s = len u.2)
    (b : ℕ → Occ F) (g : ℕ → ℝ → Plane) (tr : ∀ n, Trace J S u s n (b n) (g n))
    (free : ∀ n, ((b n).1, g n 0) ∉ branchSites J) :
    ∃ n, n < leg.time ∧ (b n).1 = false ∧ g n 0 ∈ J.junctions .source ∧
      Arrival D (len u.2) (owner (b n)) (g n) := by
  have rad : 0 < ((layout F).lines.whole u).rad := by
    change 0 < (len u.2 - 0) / 2
    rw [sub_zero]
    exact half_pos (pos _)
  obtain ⟨x, y, lab, _, _, first, ret, last, _, hy⟩ := leg.path (origin rad)
  change x.label = u at lab
  change y.label = v at last
  have final := ((tr leg.time).run_at hs x lab).1
  rw [ret] at final
  have bit : (b leg.time).1 = true := by rw [← final, last, hv.1]
  have exterior := (tr leg.time).exterior_end (by rw [← final]; exact hy.1)
  by_contra none
  have march (n : ℕ) (le : n ≤ leg.time) :
      RightCorner (D.placed (phase (b n)) (owner (b n))) (b n).1 (g n) ∧ n < leg.time := by
    induction n with
    | zero => exact ⟨(tr 0).start_corner two hu hs, first.1⟩
    | succ n ih =>
      obtain ⟨corner, _⟩ := ih (Nat.le_of_succ_le le)
      have flip := ((tr n).advance (tr (n+1)) hs).1
      have carry := (tr n).move_corner (tr (n+1)) hs corner
      have from_square (out : g (n+1) 0 ∉ interior (outerRegion (phase (b (n+1))))) :
          (b n).1 = true := by
        cases h : (b n).1
        · rw [h] at carry
          exact (out ((tr (n+1)).interior_end carry)).elim
        · rfl
      have lt : n+1 < leg.time := by
        refine le.lt_of_ne fun eq => ?_
        rw [← eq] at bit exterior
        rw [from_square exterior.2] at flip
        exact Bool.false_ne_true (flip.symm.trans bit)
      obtain ⟨ne, inside⟩ := (tr n).switch_owner (tr (n+1)) hs x lab
        (first.2.2 _ (Nat.succ_pos n) lt)
      have bd := (tr n).move_boundary (tr (n+1)) hs
      have hz := left_mem_Icc.mpr (pos u.2).le
      have pair : ContactPair D (phase (b (n+1))) (g (n+1) 0) (owner (b n)) (owner (b (n+1))) :=
        contactPair_of_free (free _) ne (bd 0 hz) ((tr (n+1)).boundary 0 hz)
      by_cases h : g (n+1) 0 ∈ interior (outerRegion (phase (b (n+1))))
      · refine ⟨?_, lt⟩
        rw [flip]
        exact pair.switch_corner h (tr (n+1)).metric carry
      have prev := from_square h
      rw [prev] at flip carry
      have src : (b (n+1)).1 = false := flip
      have ph : phase (b (n+1)) = .source := congrArg phaseOfBit src
      rw [ph] at pair bd inside h carry
      have edge : g (n+1) 0 ∈ frontier (outerRegion .source) :=
        ⟨closure_mono (Alpha.placedSubset D .source _) (bd 0 hz).1, h⟩
      exact (none ⟨n+1, lt, src, (J.junctionExact _ _).mpr
        ⟨edge, two_owners pair.left pair.right ne⟩, edge, inside, _, pair, carry, bd⟩).elim
  exact (lt_irrefl _) (march leg.time le_rfl).2

end CurvedDudeney.Direct.Carrier
