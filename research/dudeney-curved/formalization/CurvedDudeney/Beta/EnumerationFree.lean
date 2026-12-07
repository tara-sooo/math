import CurvedDudeney.Beta.RoundTwoFinite
import CurvedDudeney.StraightClosure

/-! # Whole residual saturation, v5
No ray selection or recurrence hypothesis occurs in these arguments. -/

namespace CurvedDudeney.Beta

open Set

noncomputable section

theorem residual_ordinary_forward {D : Three} {I : Incidence D}
    {F : Skeleton I} (S : SkeletonCertificate F) {c : Placement}
    {p q : IntrinsicPoint D} (h : Ordinary I c p q)
    (hp : p ∈ F.residual) : q ∈ F.residual := by
  have hn := residual_outside_of_exact S.seedsExact S.residualExact hp
  have hm : ¬ Selected F q := fun hq => hn ((S.ordinaryClosed c p q h).mpr hq)
  obtain ⟨r, hr, hpath⟩ := (S.residualExact p).mp hp
  exact (S.residualExact q).mpr
    ⟨r, hr, hpath.tail ⟨hn, hm, h.1, ⟨c, h.2.1⟩⟩⟩

theorem residual_ordinary_iff {D : Three} {I : Incidence D}
    {F : Skeleton I} (S : SkeletonCertificate F) {c : Placement}
    {p q : IntrinsicPoint D} (h : Ordinary I c p q) :
    p ∈ F.residual ↔ q ∈ F.residual :=
  ⟨residual_ordinary_forward S h, residual_ordinary_forward S (ordinary_symm h)⟩

theorem residualClosure_subset_frontier {D : Three} {I : Incidence D}
    (F : Skeleton I) (i : Fin 3) :
    residualClosure F i ⊆ frontier (D.pieces i) := by
  unfold residualClosure
  apply closure_minimal
  · rintro x ⟨p, _, ho, rfl⟩
    rw [← ho]
    exact p.onBoundary
  · exact isClosed_frontier

theorem residualClosure_compact {D : Three} {I : Incidence D}
    (F : Skeleton I) (i : Fin 3) : IsCompact (residualClosure F i) :=
  (piece_frontier_compact D i).of_isClosed_subset isClosed_closure
    (residualClosure_subset_frontier F i)

/-- A local ordinary chart excludes only marks of its own placement. -/
theorem ordinary_chart_at {D : Three} {I : Incidence D}
    (J : IncidenceGeometry I) {c : Placement} {p q : IntrinsicPoint D}
    (h : Ordinary I c p q) :
    ∃ U : Set Plane, IsOpen U ∧ p.point ∈ U ∧
      ∀ r : IntrinsicPoint D, r.owner = p.owner → r.point ∈ U →
        ∃ s : IntrinsicPoint D, s.owner = q.owner ∧
          s.point = ordinaryTransport D c p.owner q.owner r.point ∧ Ordinary I c r s := by
  obtain ⟨V, hV, hpV, hmap⟩ := ordinary_intrinsic_neighborhood J h
  let U := V ∩ (↑(I.marks c p.owner) : Set Plane)ᶜ
  have hU : IsOpen U :=
    hV.inter (I.marks c p.owner).finite_toSet.isClosed.isOpen_compl
  refine ⟨U, hU, ⟨hpV, h.2.2.1⟩, ?_⟩
  intro r ho hr
  have hrb : r.point ∈ frontier (D.pieces p.owner) := by
    rw [← ho]
    exact r.onBoundary
  let s : IntrinsicPoint D :=
    ⟨q.owner, ordinaryTransport D c p.owner q.owner r.point, hmap r.point hrb hr.1⟩
  have hphys : physical c r = physical c s := by
    rw [physical_eq_motion, physical_eq_motion]
    change placementMotion D c r.owner r.point =
      placementMotion D c q.owner (ordinaryTransport D c p.owner q.owner r.point)
    rw [ho, ordinaryTransport_actual]
  have hrmark : r.point ∉ I.marks c r.owner := by
    rw [ho]
    exact hr.2
  have hsmark : s.point ∉ I.marks c s.owner :=
    fun he => hrmark ((marks_match J hphys).mpr he)
  refine ⟨s, rfl, rfl, ?_⟩
  exact ⟨ho.trans_ne h.1, hphys, hrmark, hsmark⟩

/-- Local isometries preserve the closure of the entire residual set. -/
theorem residualClosure_forward {D : Three} {I : Incidence D}
    {F : Skeleton I} (J : IncidenceGeometry I) (S : SkeletonCertificate F)
    {c : Placement} {p q : IntrinsicPoint D} (h : Ordinary I c p q)
    (hp : p.point ∈ residualClosure F p.owner) :
    q.point ∈ residualClosure F q.owner := by
  obtain ⟨U, hU, hpU, hchart⟩ := ordinary_chart_at J h
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hU p.point hpU
  unfold residualClosure at hp ⊢
  apply Metric.mem_closure_iff.mpr
  intro ε hε
  obtain ⟨z, hz, hd⟩ := Metric.mem_closure_iff.mp hp (min ε δ) (lt_min hε hδ)
  obtain ⟨r, hr, ho, he⟩ := hz
  have hzU : z ∈ U := hball (by
    rw [Metric.mem_ball, dist_comm]
    exact lt_of_lt_of_le hd (min_le_right ε δ))
  obtain ⟨s, hso, hsp, hrs⟩ := hchart r ho (he ▸ hzU)
  refine ⟨s.point, ⟨s, residual_ordinary_forward S hrs hr, hso, rfl⟩, ?_⟩
  rw [hsp, ← he, ← ordinaryTransport_point h,
    (ordinaryTransport D c p.owner q.owner).isometry.dist_eq]
  exact lt_of_lt_of_le hd (min_le_left ε δ)

theorem residualClosure_ordinary_iff {D : Three} {I : Incidence D}
    {F : Skeleton I} (J : IncidenceGeometry I) (S : SkeletonCertificate F)
    {c : Placement} {p q : IntrinsicPoint D} (h : Ordinary I c p q) :
    p.point ∈ residualClosure F p.owner ↔ q.point ∈ residualClosure F q.owner :=
  ⟨residualClosure_forward J S h, residualClosure_forward J S (ordinary_symm h)⟩

/-- Transport of the nonisolated part, not merely of a chosen orbit. -/
theorem residualSupport_forward {D : Three} {I : Incidence D}
    {F : Skeleton I} (J : IncidenceGeometry I) (S : SkeletonCertificate F)
    {c : Placement} {p q : IntrinsicPoint D} (h : Ordinary I c p q)
    (hp : p.point ∈ residualSupport F p.owner) :
    q.point ∈ residualSupport F q.owner := by
  refine ⟨residualClosure_forward J S h hp.1, ?_⟩
  intro ε hε
  obtain ⟨U, hU, hpU, hchart⟩ := ordinary_chart_at J h
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hU p.point hpU
  obtain ⟨y, hy, hyne, hd⟩ := hp.2 (min ε δ) (lt_min hε hδ)
  let r : IntrinsicPoint D := ⟨p.owner, y, residualClosure_subset_frontier F _ hy⟩
  have hrU : r.point ∈ U :=
    hball (by rw [Metric.mem_ball]; exact lt_of_lt_of_le hd (min_le_right ε δ))
  obtain ⟨s, hso, hsp, hrs⟩ := hchart r rfl hrU
  have hsk := residualClosure_forward J S hrs hy
  refine ⟨s.point, ?_, ?_, ?_⟩
  · rw [← hso]
    exact hsk
  · rw [hsp, ← ordinaryTransport_point h]
    exact (ordinaryTransport D c p.owner q.owner).injective.ne hyne
  · rw [hsp, ← ordinaryTransport_point h,
      (ordinaryTransport D c p.owner q.owner).isometry.dist_eq]
    exact lt_of_lt_of_le hd (min_le_left ε δ)

theorem residualSupport_ordinary_iff {D : Three} {I : Incidence D}
    {F : Skeleton I} (J : IncidenceGeometry I) (S : SkeletonCertificate F)
    {c : Placement} {p q : IntrinsicPoint D} (h : Ordinary I c p q) :
    p.point ∈ residualSupport F p.owner ↔ q.point ∈ residualSupport F q.owner :=
  ⟨residualSupport_forward J S h, residualSupport_forward J S (ordinary_symm h)⟩

/-- A relative neighborhood consisting of straight germs misses K.
This does not exclude endpoints having just one straight germ. -/
theorem residualClosure_misses_straight_neighborhood {D : Three} {I : Incidence D}
    {F : Skeleton I} (S : SkeletonCertificate F) (i : Fin 3) {U : Set Plane}
    (hU : IsOpen U) {x : Plane} (hx : x ∈ U)
    (hstraight : ∀ p : IntrinsicPoint D, p.owner = i → p.point ∈ U → StraightGerm p) :
    x ∉ residualClosure F i := by
  intro hk
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hU x hx
  unfold residualClosure at hk
  obtain ⟨y, hy, hd⟩ := Metric.mem_closure_iff.mp hk δ hδ
  obtain ⟨p, hp, ho, he⟩ := hy
  have hyU : y ∈ U := hball (by rw [Metric.mem_ball, dist_comm]; exact hd)
  exact S.noStraight p hp (hstraight p ho (he ▸ hyU))

/-- A subset with ordinary partners of both colors, all unmarked, is
disjoint from residual saturation. Finiteness is not needed here. -/
theorem residual_misses_ordinary_pocket {D : Three} {I : Incidence D}
    {F : Skeleton I} (J : IncidenceGeometry I) (S : SkeletonCertificate F)
    (U : Set (IntrinsicPoint D))
    (unmarked : ∀ p ∈ U, ¬ Marked I p)
    (paired : ∀ p ∈ U, ∀ c : Placement, ∃ q ∈ U, Ordinary I c p q)
    {p : IntrinsicPoint D} (hp : p ∈ U) : p ∉ F.residual := by
  have forward : ∀ {a b : IntrinsicPoint D}, ResidualContact F a b → a ∈ U → b ∈ U := by
    intro a b hab ha
    obtain ⟨c, hc⟩ := hab.2.2.2
    obtain ⟨q, hq, haq⟩ := paired a ha c
    have he : b = q :=
      J.localUnique c a b q (fun hm => unmarked a ha ⟨c, hm⟩)
        hab.2.2.1 haq.1 hc haq.2.1
    exact he ▸ hq
  apply residual_misses_closed_unmarked S U _ unmarked hp
  intro a b h
  constructor
  · exact forward h
  · obtain ⟨c, hc⟩ := h.2.2.2
    exact forward ⟨h.2.1, h.1, h.2.2.1.symm, ⟨c, hc.symm⟩⟩

/-- Each added cut has a unique source port in the same placement. -/
theorem ordinary_port_target_injective {D : Three} {I : Incidence D}
    (J : IncidenceGeometry I) {A : Set (ResidualPort D)}
    (target : A → IntrinsicPoint D)
    (actual : ∀ a : A, Ordinary I a.val.2 a.val.1 (target a)) :
    Function.Injective (fun a : A => (target a, a.val.2)) := by
  intro a b he
  have hc : a.val.2 = b.val.2 := congrArg Prod.snd he
  have hq : target a = target b := congrArg Prod.fst he
  have ha := ordinary_symm (actual a)
  have hb := ordinary_symm (actual b)
  rw [← hc, ← hq] at hb
  apply Subtype.ext
  exact Prod.ext (J.localUnique _ _ _ _ ha.2.2.1 ha.1 hb.1 ha.2.1 hb.2.1) hc

theorem marked_other_of_not_used {D : Three} {I : Incidence D}
    (p : IntrinsicPoint D) (c : Placement) (hm : Marked I p)
    (hn : ¬ MarkedPort I (p, c)) : MarkedPort I (p, c.other) := by
  obtain ⟨d, hd⟩ := hm
  cases c <;> cases d <;> first | exact hd | exact (hn hd).elim

/-- Finiteness of every owner closure suffices for finite saturation. -/
theorem finiteResidual_of_finite_closures {D : Three} {I : Incidence D}
    {F : Skeleton I} (h : ∀ i, (residualClosure F i).Finite) : FiniteResidual F := by
  classical
  let K := fun i : Fin 3 => residualClosure F i
  letI (i : Fin 3) : Fintype (K i) := (h i).fintype
  let f : F.residual → Σ i : Fin 3, K i := fun p =>
    ⟨p.val.owner, ⟨p.val.point, subset_closure ⟨p.val, p.property, rfl, rfl⟩⟩⟩
  have hf : Function.Injective f := by
    intro p q hpq
    apply Subtype.ext
    apply intrinsic_eq
    · exact congrArg Sigma.fst hpq
    · exact congrArg (fun z : Σ i : Fin 3, K i => z.2.val) hpq
  change Finite F.residual
  exact Finite.of_injective f hf

end

end CurvedDudeney.Beta
