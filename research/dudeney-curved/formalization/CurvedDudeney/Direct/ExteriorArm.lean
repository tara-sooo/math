import CurvedDudeney.Direct.CornerArrival
import CurvedDudeney.Delta.RoundTwoArcs

/-!
For fixed distinct pieces all their common points lie on a single cut.
At an exterior endpoint the shared straight arm already covers that cut
locally, so a perpendicular boundary sample must be on the outer polygon.
-/
set_option autoImplicit false
noncomputable section
namespace CurvedDudeney.Direct.Carrier
open Set Beta Filter Topology
open scoped Classical

private theorem contact_arc {X : Set Plane} {P : Fin 3 → Set Plane}
    (T : TwoCuts X P) {i j : Fin 3} (ne : i ≠ j) {p : Plane}
    (hp : p ∈ frontier X) (both : p ∈ P i ∩ P j) :
    ∃ a : Arc, a.start = p ∧ P i ∩ P j ⊆ a.carrier := by
  obtain ⟨fst, snd⟩ := Alpha.twoCuts_intersections T
  have he (k : Fin 3) : k = T.labels 0 ∨ k = T.labels 1 ∨ k = T.labels 2 := by
    obtain ⟨l, rfl⟩ := T.labels.surjective k
    fin_cases l <;> simp
  have cases' : P i ∩ P j ⊆ T.first.cut.arc.carrier ∨ P i ∩ P j ⊆ T.second.cut.arc.carrier := by
    rcases he i with rfl | rfl | rfl <;> rcases he j with rfl | rfl | rfl
    · exact (ne rfl).elim
    · exact .inr snd.le
    · exact .inl fun _ h => fst.le ⟨.inl h.1, h.2⟩
    · exact .inr fun _ h => snd.le ⟨h.2, h.1⟩
    · exact (ne rfl).elim
    · exact .inl fun _ h => fst.le ⟨.inr h.1, h.2⟩
    · exact .inl fun _ h => fst.le ⟨.inl h.2, h.1⟩
    · exact .inl fun _ h => fst.le ⟨.inr h.2, h.1⟩
    · exact (ne rfl).elim
  have arc : ∃ a : Arc, (p = a.start ∨ p = a.finish) ∧ P i ∩ P j ⊆ a.carrier := by
    rcases cases' with sub | sub
    · refine ⟨_, ?_, sub⟩
      simpa only [Alpha.firstEndpoints, Finset.mem_insert, Finset.mem_singleton] using
        (Alpha.first_cut_frontier_iff T hp).mp (sub both)
    · refine ⟨_, ?_, sub⟩
      simpa only [Alpha.secondEndpoints, Finset.mem_insert, Finset.mem_singleton] using
        (Alpha.second_cut_frontier_iff T hp).mp (sub both)
  obtain ⟨a, start | finish, sub⟩ := arc
  · exact ⟨a, start.symm, sub⟩
  · exact ⟨Delta.reverseArc a, (Delta.reverseArc_start a).trans finish.symm,
      by rwa [Delta.reverseArc_carrier]⟩

private theorem nearby_edges (p : Plane) :
    ∀ᶠ q in 𝓝 p, ∀ l, Eta.heightBary q l = 0 → Eta.heightBary p l = 0 := by
  rw [eventually_all]
  intro l
  by_cases h : Eta.heightBary p l = 0
  · exact Eventually.of_forall fun _ _ => h
  exact (((Eta.heightBary_continuous l).tendsto p).eventually
    (isClosed_singleton.isOpen_compl.mem_nhds h)).mono fun _ ne e => (ne e).elim

variable {D : Three} {I : Incidence D} {F : Skeleton I}
  {J : IncidenceGeometry I} {S : SkeletonCertificate F}
  {u a : Occ F} {s : ℝ} {k : ℕ} {f : ℝ → Plane}

/-- A single nonzero sample q on a side through the junction suffices.
The two straight arms are perpendicular by their three distances. -/
theorem Trace.exterior_arm (tr : Trace J S u s k a f) (src : a.1 = false)
    (arr : Arrival D (len u.2) (owner a) f) :
    ∃ (l : Fin 3) (r : ℝ) (q : Plane), r ∈ Ioo 0 (len u.2) ∧
      Eta.heightBary (f 0) l = 0 ∧ Eta.heightBary q l = 0 ∧
      dist q (f 0) = r ∧ dist (f r) q ^ 2 = 2 * r ^ 2 := by
  obtain ⟨i, pair, corner, bd⟩ := arr.incoming
  have both : f '' Icc 0 (len u.2) ⊆ D.placed .source i ∩ D.placed .source (owner a) := by
    rintro _ ⟨t, ht, rfl⟩
    have hit := tr.boundary _ ht
    rw [phase, src] at hit
    exact ⟨Alpha.frontierPlacedSubset _ _ _ (bd _ ht), Alpha.frontierPlacedSubset _ _ _ hit⟩
  have start : f 0 ∈ f '' Icc 0 (len u.2) := mem_image_of_mem _ (left_mem_Icc.mpr (pos _).le)
  obtain ⟨arc, root, sub⟩ := contact_arc I.source pair.ne arr.exterior (both start)
  have non : ∃ z ∈ f '' Icc 0 (len u.2), z ≠ f 0 :=
    ⟨_, mem_image_of_mem _ (right_mem_Icc.mpr (pos _).le), tr.metric.injective.ne (pos _).ne'⟩
  have germ := arc_near arc root (isPreconnected_Icc.image _ tr.metric.continuous.continuousOn)
    start non (both.trans sub)
  obtain ⟨δ, hd, near⟩ := Metric.mem_nhds_iff.mp (germ.and (nearby_edges (f 0)))
  obtain ⟨ρ, hr, switch⟩ := pair.near
  obtain ⟨r, sample, small⟩ := (corner.and (eventually_mem_set.mpr
    (Ioo_mem_nhdsGT (lt_min (pos u.2) (lt_min hd hr))))).exists
  obtain ⟨q, hq, d, right⟩ := sample.arm
  obtain ⟨hl, rest⟩ := lt_min_iff.mp small.2
  obtain ⟨hd', hr'⟩ := lt_min_iff.mp rest
  obtain ⟨along, edge⟩ := near (show q ∈ Metric.ball (f 0) δ from d.trans_lt hd')
  have qi := Alpha.frontierPlacedSubset D .source i hq
  have outside : q ∉ interior triangle := by
    intro inside
    have qj := (switch q (d.trans_lt hr') inside).2 hq
    obtain ⟨t, ht, eq⟩ := along (sub ⟨qi, Alpha.frontierPlacedSubset _ _ _ qj⟩)
    rw [← eq, tr.metric.dist_eq, Real.dist_eq, sub_zero, abs_of_nonneg ht.1] at d
    rw [← eq, d, dist_self] at right
    nlinarith only [right, sq_pos_of_pos small.1]
  have active : ∃ l, Eta.heightBary q l = 0 := by
    by_contra! miss
    exact outside (Eta.triangle_interior_of_heightBary_pos fun l =>
      (Eta.heightBary_nonneg (Alpha.placedSubset D .source i qi) l).lt_of_ne (miss l).symm)
  obtain ⟨l, side⟩ := active
  exact ⟨l, r, q, ⟨small.1, hl⟩, edge _ side, side, d, right⟩

end CurvedDudeney.Direct.Carrier
