import Mathlib.Topology.MetricSpace.Thickening
import CurvedDudeney.ArcPacking
import CurvedDudeney.StraightClosure
import CurvedDudeney.Alpha.Extraction
import CurvedDudeney.Alpha.EnumerationFree

/-! # Whole residual saturation, v5
No ray selection or recurrence hypothesis occurs in these arguments. -/

namespace CurvedDudeney.Beta

open Set
open scoped BigOperators

set_option autoImplicit false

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
  exact ⟨fun he => h.1 (ho.symm.trans he), hphys, hrmark, hsmark⟩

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
  rw [hsp, he, ← ordinaryTransport_point h,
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
    rw [he]
    exact hq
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
  change (target a, a.val.2) = (target b, b.val.2) at he
  have hpair := Prod.mk.inj he
  have hc : a.val.2 = b.val.2 := hpair.2
  have hq : target a = target b := hpair.1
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

/-- The finite actual set of two-sided marked cuts. -/
def residualCuts {D : Three} {I : Incidence D} (F : Skeleton I) :
    Finset (IntrinsicPoint D) :=
  (marked_finite.subset (show {p : IntrinsicPoint D | TwoSidedSupport F p ∧ Marked I p} ⊆
    {p : IntrinsicPoint D | Marked I p} from fun _ h => h.2)).toFinset

theorem residualCuts_exact {D : Three} {I : Incidence D} (F : Skeleton I)
    (p : IntrinsicPoint D) :
    p ∈ residualCuts F ↔ TwoSidedSupport F p ∧ Marked I p := by
  simp [residualCuts]

/-- Each cut has exactly two ports, even if one port is not marked. -/
def residualCutPorts {D : Three} {I : Incidence D} (F : Skeleton I) :
    Finset (ResidualPort D) :=
  (residualCuts F).product {Placement.source, Placement.target}

theorem residualCutPorts_exact {D : Three} {I : Incidence D} (F : Skeleton I)
    (p : ResidualPort D) : p ∈ residualCutPorts F ↔ p.1 ∈ residualCuts F := by
  rcases p with ⟨p, c⟩
  cases c <;> simp [residualCutPorts]

theorem residualCutPorts_card {D : Three} {I : Incidence D} (F : Skeleton I) :
    (residualCutPorts F).card = 2 * (residualCuts F).card := by
  rw [residualCutPorts, Finset.product_eq_sprod, Finset.card_product]
  simp [Nat.mul_comm]

def residualMarkedPorts {D : Three} {I : Incidence D} (F : Skeleton I) :
    Finset (ResidualPort D) := by
  classical
  exact (residualCutPorts F).filter (MarkedPort I)

theorem residualMarkedPorts_exact {D : Three} {I : Incidence D} (F : Skeleton I)
    (p : ResidualPort D) :
    p ∈ residualMarkedPorts F ↔ p.1 ∈ residualCuts F ∧ MarkedPort I p := by
  classical
  simp [residualMarkedPorts, residualCutPorts_exact]

def residualAddedPorts {D : Three} {I : Incidence D} (F : Skeleton I) :
    Finset (ResidualPort D) := by
  classical
  exact (residualCutPorts F).filter fun p => ¬ MarkedPort I p ∧
    ∃ q : IntrinsicPoint D, Ordinary I p.2 p.1 q ∧
      TwoSidedSupport F q ∧ ¬ Marked I q

theorem residualAddedPorts_exact {D : Three} {I : Incidence D} (F : Skeleton I)
    (p : ResidualPort D) :
    p ∈ residualAddedPorts F ↔ p.1 ∈ residualCuts F ∧ ¬ MarkedPort I p ∧
    ∃ q : IntrinsicPoint D, Ordinary I p.2 p.1 q ∧
      TwoSidedSupport F q ∧ ¬ Marked I q := by
  classical
  simp [residualAddedPorts, residualCutPorts_exact]

def residualAddedTarget {D : Three} {I : Incidence D} {F : Skeleton I}
    (p : {p : ResidualPort D // p ∈ residualAddedPorts F}) :
    IntrinsicPoint D :=
  Classical.choose ((residualAddedPorts_exact F p.val).mp p.property).2.2

theorem residualAddedTarget_spec {D : Three} {I : Incidence D} {F : Skeleton I}
    (p : {p : ResidualPort D // p ∈ residualAddedPorts F}) :
    Ordinary I p.val.2 p.val.1 (residualAddedTarget p) ∧
      TwoSidedSupport F (residualAddedTarget p) ∧ ¬ Marked I (residualAddedTarget p) :=
  Classical.choose_spec ((residualAddedPorts_exact F p.val).mp p.property).2.2

theorem residualAddedTarget_injective {D : Three} {I : Incidence D}
    {F : Skeleton I} (J : IncidenceGeometry I) :
    Function.Injective (fun p : {p : ResidualPort D // p ∈ residualAddedPorts F} =>
      (residualAddedTarget p, p.val.2)) :=
  ordinary_port_target_injective J
    (A := {p | p ∈ residualAddedPorts F}) (fun p => residualAddedTarget p)
    (fun p => (residualAddedTarget_spec p).1)

/-- The injection uses the original cut and the opposite color. It
does not identify distinct colors at one physical point. -/
theorem residualAdded_le_marked {D : Three} {I : Incidence D}
    (F : Skeleton I) : (residualAddedPorts F).card ≤ (residualMarkedPorts F).card := by
  classical
  let f : {p : ResidualPort D // p ∈ residualAddedPorts F} →
      {p : ResidualPort D // p ∈ residualMarkedPorts F} := fun p =>
    ⟨(p.val.1, p.val.2.other), (residualMarkedPorts_exact F _).mpr
      ⟨((residualAddedPorts_exact F p.val).mp p.property).1,
        marked_other_of_not_used p.val.1 p.val.2
          ((residualCuts_exact F p.val.1).mp
            ((residualAddedPorts_exact F p.val).mp p.property).1).2
          ((residualAddedPorts_exact F p.val).mp p.property).2.1⟩⟩
  have hf : Function.Injective f := by
    intro p q he
    apply Subtype.ext
    have h1 : p.val.1 = q.val.1 := congrArg (fun x => x.val.1) he
    have h2 : p.val.2.other = q.val.2.other := congrArg (fun x => x.val.2) he
    apply Prod.ext h1
    cases hp : p.val.2 <;> cases hq : q.val.2 <;>
      simp_all [Placement.other]
  simpa only [Fintype.card_coe] using Fintype.card_le_of_injective f hf

/-- Reusable periodic orbit exclusion. The index set can be a finite
cycle; both ordinary partners are supplied by the successor permutation
and its inverse. -/
theorem residual_misses_alternating_cycle {D : Three} {I : Incidence D}
    {F : Skeleton I} (J : IncidenceGeometry I) (S : SkeletonCertificate F)
    {σ : Type*} (next : σ ≃ σ) (p : σ → IntrinsicPoint D) (c : σ → Placement)
    (hstep : ∀ s, Ordinary I (c s) (p s) (p (next s)))
    (hflip : ∀ s, c (next s) = (c s).other)
    (hu : ∀ s, ¬ Marked I (p s)) (s : σ) : p s ∉ F.residual := by
  apply residual_misses_ordinary_pocket J S (Set.range p) _ _ ⟨s, rfl⟩
  · rintro _ ⟨t, rfl⟩
    exact hu t
  · rintro _ ⟨t, rfl⟩ d
    by_cases hd : d = c t
    · exact ⟨p (next t), ⟨next t, rfl⟩, hd.symm ▸ hstep t⟩
    · have he : d = c (next.symm t) := by
        have hh := hflip (next.symm t)
        rw [next.apply_symm_apply] at hh
        rw [eq_other_of_ne d (c t) hd, hh]
        cases c (next.symm t) <;> rfl
      have hh := ordinary_symm (hstep (next.symm t))
      rw [next.apply_symm_apply, ← he] at hh
      exact ⟨p (next.symm t), ⟨next.symm t, rfl⟩, hh⟩

/-- Packing plus exclusion of repeated nonexceptional states. No
infinite orbit or recurrence hypothesis enters the conclusion. -/
theorem finite_gap_family_of_no_repeat {σ A : Type*}
    (f : σ → σ) (size : σ → A) (E : Set σ) (hE : E.Finite)
    (hfiber : ∀ a, {x | size x = a}.Finite)
    (hpres : ∀ x, x ∉ E → size (f x) = size x)
    (hrepeat : ∀ s i j, i < j → walk f s i = walk f s j →
      ∃ n, walk f s n ∈ E) : (Set.univ : Set σ).Finite := by
  apply finite_gap_family f size E hE hfiber hpres
  intro s
  by_contra hn
  rcases finite_or_hits_exception f size E s hfiber hpres with hf | he
  · have hinj : Function.Injective (walk f s) := by
      intro i j h
      rcases lt_trichotomy i j with hlt | he | hgt
      · exact (hn (hrepeat s i j hlt h)).elim
      · exact he
      · exact (hn (hrepeat s j i hgt h.symm)).elim
    letI : Finite (Set.range (walk f s)) := hf
    let g : ℕ → Set.range (walk f s) := fun i => ⟨walk f s i, ⟨i, rfl⟩⟩
    have hg : Function.Injective g := fun i j h => hinj (congrArg Subtype.val h)
    letI : Finite ℕ := Finite.of_injective g hg
    exact not_finite ℕ
  · exact hn he

/-- Local two-sided support is invariant under an ordinary contact,
including a mark of the opposite placement at either point. -/
theorem twoSidedSupport_forward {D : Three} {I : Incidence D}
    {F : Skeleton I} (J : IncidenceGeometry I) (S : SkeletonCertificate F)
    {c : Placement} {p q : IntrinsicPoint D} (h : Ordinary I c p q)
    (hp : TwoSidedSupport F p) : TwoSidedSupport F q := by
  obtain ⟨ε, hε, hsupport⟩ := hp
  obtain ⟨U, hU, hqU, hchart⟩ := ordinary_chart_at J (ordinary_symm h)
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hU q.point hqU
  refine ⟨min ε δ, lt_min hε hδ, ?_⟩
  intro y hy
  let r : IntrinsicPoint D := ⟨q.owner, y, hy.1⟩
  have hyd : dist y q.point < min ε δ := hy.2
  have hrU : r.point ∈ U :=
    hball (by rw [Metric.mem_ball]; exact lt_of_lt_of_le hyd (min_le_right ε δ))
  obtain ⟨s, hso, hsp, hrs⟩ := hchart r rfl hrU
  have hsb : s.point ∈ frontier (D.pieces p.owner) := by
    rw [← hso]
    exact s.onBoundary
  have hsd : s.point ∈ Metric.ball p.point ε := by
    rw [Metric.mem_ball, hsp, ← ordinaryTransport_point (ordinary_symm h),
      (ordinaryTransport D c q.owner p.owner).isometry.dist_eq]
    exact lt_of_lt_of_le hyd (min_le_left ε δ)
  have hs : s.point ∈ residualSupport F s.owner := by
    rw [hso]
    exact hsupport ⟨hsb, hsd⟩
  exact residualSupport_forward J S (ordinary_symm hrs) hs

theorem twoSidedSupport_ordinary_iff {D : Three} {I : Incidence D}
    {F : Skeleton I} (J : IncidenceGeometry I) (S : SkeletonCertificate F)
    {c : Placement} {p q : IntrinsicPoint D} (h : Ordinary I c p q) :
    TwoSidedSupport F p ↔ TwoSidedSupport F q :=
  ⟨twoSidedSupport_forward J S h, twoSidedSupport_forward J S (ordinary_symm h)⟩

/-- Construction of the actual port inventory once the three remaining
geometric counting statements have been proved for these precise sets. -/
def portInventory_of_counts {D : Three} {I : Incidence D}
    {F : Skeleton I} (J : IncidenceGeometry I) (pairs : ℕ)
    (hcount : 2 * (residualCuts F).card =
      (residualMarkedPorts F).card + 2 * pairs + (residualAddedPorts F).card)
    (heven : (residualAddedPorts F).card % 2 = 0)
    (hpos : ¬ FiniteResidual F → 0 < (residualAddedPorts F).card) : PortInventory F where
  cuts := residualCuts F
  cutsExact := residualCuts_exact F
  marked := residualMarkedPorts F
  markedExact := residualMarkedPorts_exact F
  added := residualAddedPorts F
  addedExact := residualAddedPorts_exact F
  addedTarget := residualAddedTarget
  addedActual := fun p => (residualAddedTarget_spec p).1
  addedInterior := fun p => (residualAddedTarget_spec p).2
  addedInjective := residualAddedTarget_injective J
  pairs := pairs
  count := hcount
  addedEven := heven
  addedLeMarked := residualAdded_le_marked F
  nonzeroOfInfinite := hpos

/-- An odd positive contribution at each active site implies that a
positive even total at at most three active sites uses exactly two.
The site type may distinguish the same point in different placements. -/
theorem two_active_sites_of_odd_contributions {X : Type*} (A : Finset X)
    (weight : X → ℕ) (hw : ∀ x ∈ A, weight x = 1 ∨ weight x = 3)
    (hbound : A.card ≤ 3) (hpos : 0 < ∑ x ∈ A, weight x)
    (heven : (∑ x ∈ A, weight x) % 2 = 0) : A.card = 2 := by
  classical
  have hmod : ∀ B : Finset X, (∀ x ∈ B, weight x = 1 ∨ weight x = 3) →
      (∑ x ∈ B, weight x) % 2 = B.card % 2 := by
    intro B
    induction B using Finset.induction_on with
    | empty => simp
    | @insert a B ha ih =>
      intro hB
      have hh := ih (fun x hx => hB x (Finset.mem_insert_of_mem hx))
      have hwa := hB a (Finset.mem_insert_self a B)
      rw [Finset.sum_insert ha, Finset.card_insert_of_notMem ha]
      rcases hwa with h | h <;> omega
  have hn : A.card ≠ 0 := by
    intro h
    have hA := Finset.card_eq_zero.mp h
    simp [hA] at hpos
  have hh := hmod A hw
  omega


/-- Every point of an actual nondegenerate straight arc has a straight
germ, whether the point is an endpoint or not. -/
theorem straightGerm_of_straight_carrier {D : Three} (a : IntrinsicArc D)
    (hs : a.arc.IsStraight) (p : IntrinsicPoint D) (ho : p.owner = a.owner)
    (hp : p.point ∈ a.arc.carrier) : StraightGerm p := by
  have hc : Convex ℝ a.arc.carrier := by rw [hs]; exact convex_segment (𝕜 := ℝ) a.arc.start a.arc.finish
  obtain ⟨y, hy, hyA⟩ : ∃ y : Plane, p.point ≠ y ∧ y ∈ a.arc.carrier := by
    by_cases he : p.point = a.arc.start
    · exact ⟨a.arc.finish, by rw [he]; exact Alpha.arc_start_ne_finish a.arc, arcEnd_mem a.arc true⟩
    · exact ⟨a.arc.start, he, arcEnd_mem a.arc false⟩
  apply (straightGerm_iff_segment p).mpr
  refine ⟨y, hy, ?_⟩
  rw [ho]
  exact (hc.segment_subset hp hyA).trans a.boundary

/-- No straight open arc meets the residual closure. This holds for
unselected straight arcs too; no exclusion of one-sided endpoints. -/
theorem residualClosure_noStraightInterior {D : Three} {I : Incidence D}
    {F : Skeleton I} (S : SkeletonCertificate F) (a : IntrinsicArc D)
    (hs : a.arc.IsStraight) : Disjoint (arcOpen a.arc) (residualClosure F a.owner) := by
  obtain ⟨U, hU, he⟩ := arcOpen_relative_jordan
    (Alpha.jordanPieceTopology _ (D.jordan a.owner)).2.2.2.2 a.arc a.boundary
  apply Set.disjoint_left.mpr
  intro x hx hk
  rw [he] at hx
  apply residualClosure_misses_straight_neighborhood S a.owner hU hx.2 _ hk
  intro p ho hp
  apply straightGerm_of_straight_carrier a hs p ho
  have hb : p.point ∈ frontier (D.pieces a.owner) := ho ▸ p.onBoundary
  have hm : p.point ∈ arcOpen a.arc := he.symm ▸ And.intro hb hp
  exact hm.1

/-- Every owner with an exterior interval has proper residual closure.
The supply is the independent local-geometry theorem of Alpha. -/
theorem residualClosure_proper_of_exterior {D : Three} {I : Incidence D}
    {F : Skeleton I} (S : SkeletonCertificate F) (H : OwnerExteriorStraight D)
    (i : Fin 3) : residualClosure F i ⊂ frontier (D.pieces i) := by
  obtain ⟨p, ho, a, ha, hs, _, _⟩ := H i
  obtain ⟨x, hx⟩ := (Alpha.arc_upstream a.arc).nonempty_diff
  refine ⟨residualClosure_subset_frontier F i, ?_⟩
  intro h
  have hai : a.owner = i := ha.trans ho
  have hb : x ∈ frontier (D.pieces i) := hai ▸ a.boundary hx.1
  have hk := h hb
  exact Set.disjoint_left.mp (residualClosure_noStraightInterior S a hs) hx (hai.symm ▸ hk)

/-- One ordinary contact in a compact arc unmarked in the used color
extends to a whole match in that color. The destination is locally
constant and the actual rigid map is fixed; no arc-length hypothesis. -/
theorem ordinary_whole_arc {D : Three} {I : Incidence D}
    (J : IncidenceGeometry I) (a : IntrinsicArc D) (c : Placement)
    (hu : ∀ x ∈ a.arc.carrier, x ∉ I.marks c a.owner)
    {p q : IntrinsicPoint D} (hp : p.owner = a.owner)
    (hpA : p.point ∈ a.arc.carrier) (h : Ordinary I c p q) :
    ∀ (x : Plane) (hx : x ∈ a.arc.carrier), ∃ s : IntrinsicPoint D, s.owner = q.owner ∧
      s.point = ordinaryTransport D c a.owner q.owner x ∧
      Ordinary I c ⟨a.owner, x, a.boundary hx⟩ s := by
  classical
  let f := ordinaryTransport D c a.owner q.owner
  let T := f ⁻¹' frontier (D.pieces q.owner)
  have hT : IsClosed T := isClosed_frontier.preimage f.continuous
  have hpT : p.point ∈ T := by
    change f p.point ∈ frontier (D.pieces q.owner)
    dsimp [f]
    rw [← hp, ordinaryTransport_point h]
    exact q.onBoundary
  have hne : a.owner ≠ q.owner := hp ▸ h.1
  have actual (x : Plane) (hx : x ∈ a.arc.carrier) (hxT : x ∈ T) :
      Ordinary I c (⟨a.owner, x, a.boundary hx⟩ : IntrinsicPoint D)
        ⟨q.owner, f x, hxT⟩ := by
    have hphys : physical c (⟨a.owner, x, a.boundary hx⟩ : IntrinsicPoint D) =
        physical c ⟨q.owner, f x, hxT⟩ := by
      rw [physical_eq_motion, physical_eq_motion]
      exact (ordinaryTransport_actual D c a.owner q.owner x).symm
    exact ⟨hne, hphys, hu x hx, fun hm => hu x hx ((marks_match J hphys).mpr hm)⟩
  let Z := a.arc.carrier ∩ T
  have hloc (z : Z) : ∃ U : Set Plane, IsOpen U ∧ z.val ∈ U ∧
      ∀ x ∈ a.arc.carrier, x ∈ U → x ∈ T := by
    obtain ⟨U, hU, hzU, hmap⟩ := ordinary_chart_at J (actual z.val z.property.1 z.property.2)
    refine ⟨U, hU, hzU, ?_⟩
    intro x hx hxU
    let r : IntrinsicPoint D := ⟨a.owner, x, a.boundary hx⟩
    obtain ⟨s, hso, hsp, _⟩ := hmap r rfl hxU
    change f x ∈ frontier (D.pieces q.owner)
    rw [← hsp, ← hso]
    exact s.onBoundary
  choose U hU hmem hmap using hloc
  let V := ⋃ z : Z, U z
  have hV : IsOpen V := isOpen_iUnion hU
  have hVT : a.arc.carrier ∩ V ⊆ T := by
    rintro x ⟨hx, hxV⟩
    obtain ⟨z, hz⟩ := mem_iUnion.mp hxV
    exact hmap z x hx hz
  have hcover : a.arc.carrier ⊆ V ∪ Tᶜ := by
    intro x hx
    by_cases ht : x ∈ T
    · exact Or.inl (mem_iUnion.mpr ⟨⟨x, hx, ht⟩, hmem ⟨x, hx, ht⟩⟩)
    · exact Or.inr ht
  have hall : a.arc.carrier ⊆ T := by
    intro x hx
    by_contra hn
    have hpV : p.point ∈ V := (hcover hpA).resolve_right (fun h => h hpT)
    obtain ⟨z, hz, hzV, hzT⟩ :=
      (Alpha.arc_upstream a.arc).isArc.isConnected.2 V Tᶜ hV hT.isOpen_compl
        hcover ⟨p.point, hpA, hpV⟩ ⟨x, hx, hn⟩
    exact hzT (hVT ⟨hz, hzV⟩)
  intro x hx
  exact ⟨⟨q.owner, f x, hall hx⟩, rfl, rfl, actual x hx (hall hx)⟩

/-- Diameter packing itself, rather than an endpoint-distance proxy. -/
theorem finite_diam_arcs_in_jordan {σ : Type*} {C : Set Plane}
    (hC : IsJordanCurve C) (A : σ → Arc) (hsub : ∀ i, (A i).carrier ⊆ C)
    (hd : ∀ i j, i ≠ j → Disjoint (arcOpen (A i)) (arcOpen (A j)))
    (δ : ℝ) (hδ : 0 < δ) (hsize : ∀ i, δ ≤ Metric.diam (A i).carrier) :
    Finite σ := by
  apply finite_large_arcs_in_jordan hC A hsub hd (δ/2) (by positivity)
  intro i
  by_contra! hn
  have h := Metric.diam_le_of_forall_dist_le (s := (A i).carrier)
    (show 0 ≤ δ/2 by positivity) (fun x hx y hy => (hn x hx y hy).le)
  linarith [hsize i]

/-- An actual gap arc is determined by its open component (the closure
of that component is its compact carrier). -/
theorem residualGap_actual_arc {D : Three} {I : Incidence D} (F : Skeleton I)
    (i : Fin 3) (hK : (residualClosure F i).Nontrivial)
    {U : Set Plane} (hU : U ∈ residualGaps F i) :
    ∃ a : Arc, a.carrier ⊆ frontier (D.pieces i) ∧
      a.start ∈ residualClosure F i ∧ a.finish ∈ residualClosure F i ∧
      arcOpen a = U := by
  obtain ⟨p, hp, q, hq, hpq⟩ := hK
  obtain ⟨x, hx, he⟩ := hU
  obtain ⟨a, ha, hs, ht, hopen⟩ := jordan_gap_actual_arc
    (Alpha.jordanPieceTopology _ (D.jordan i)).2.2.2.2
    isClosed_closure (residualClosure_subset_frontier F i) hp hq hpq hx
  exact ⟨a, ha, hs, ht, hopen.trans he.symm⟩

theorem residualGaps_disjoint {D : Three} {I : Incidence D} (F : Skeleton I)
    (i : Fin 3) {U V : Set Plane} (hU : U ∈ residualGaps F i)
    (hV : V ∈ residualGaps F i) (hne : U ≠ V) : Disjoint U V := by
  apply Set.disjoint_left.mpr
  intro z hzU hzV
  obtain ⟨x, _, hx⟩ := hU
  obtain ⟨y, _, hy⟩ := hV
  rw [hx] at hzU
  rw [hy] at hzV
  exact hne (hx.trans ((connectedComponentIn_eq hzU).trans
    ((connectedComponentIn_eq hzV).symm.trans hy.symm)))

theorem residualGap_diam_pos {D : Three} {I : Incidence D} (F : Skeleton I)
    (i : Fin 3) (hK : (residualClosure F i).Nontrivial)
    {U : Set Plane} (hU : U ∈ residualGaps F i) : 0 < Metric.diam (closure U) := by
  obtain ⟨a, _, _, _, he⟩ := residualGap_actual_arc F i hK hU
  rw [← he, closure_arcOpen]
  exact Metric.diam_pos ⟨a.start, arcEnd_mem a false, a.finish, arcEnd_mem a true,
    Alpha.arc_start_ne_finish a⟩ (Alpha.arc_upstream a).isArc.isCompact.isBounded

/-- The actual positive diameter strata of gaps of the entire residual
closure are finite, with no arbitrary family of fitted gap arcs. -/
theorem residualGap_large_finite {D : Three} {I : Incidence D} (F : Skeleton I)
    (i : Fin 3) (hK : (residualClosure F i).Nontrivial) (δ : ℝ) (hδ : 0 < δ) :
    {U : Set Plane | U ∈ residualGaps F i ∧ δ ≤ Metric.diam (closure U)}.Finite := by
  classical
  let W := {U : Set Plane | U ∈ residualGaps F i ∧ δ ≤ Metric.diam (closure U)}
  choose A hsub hs ht hopen using fun U : W => residualGap_actual_arc F i hK U.property.1
  have hd (U V : W) (hne : U ≠ V) : Disjoint (arcOpen (A U)) (arcOpen (A V)) := by
    rw [hopen U, hopen V]
    exact residualGaps_disjoint F i U.property.1 V.property.1 (fun he => hne (Subtype.ext he))
  have hsize (U : W) : δ ≤ Metric.diam (A U).carrier := by
    rw [← closure_arcOpen, hopen U]
    exact U.property.2
  change Finite W
  exact finite_diam_arcs_in_jordan (Alpha.jordanPieceTopology _ (D.jordan i)).2.2.2.2
    A hsub hd δ hδ hsize

/-- For any marked point, finitely many actual gap closures meet it. -/
theorem residualGap_at_point_finite {D : Three} {I : Incidence D} (F : Skeleton I)
    (i : Fin 3) (hK : (residualClosure F i).Nontrivial) (x : Plane) :
    {U : Set Plane | U ∈ residualGaps F i ∧ x ∈ closure U}.Finite := by
  classical
  let W := {U : Set Plane | U ∈ residualGaps F i ∧ x ∈ closure U}
  choose A hsub hs ht hopen using fun U : W => residualGap_actual_arc F i hK U.property.1
  have hd (U V : W) (hne : U ≠ V) : Disjoint (arcOpen (A U)) (arcOpen (A V)) := by
    rw [hopen U, hopen V]
    exact residualGaps_disjoint F i U.property.1 V.property.1 (fun he => hne (Subtype.ext he))
  have hx (U : W) : x ∈ (A U).carrier := by
    rw [← closure_arcOpen, hopen U]
    exact U.property.2
  change Finite W
  exact finite_arcs_at_point_in_jordan (Alpha.jordanPieceTopology _ (D.jordan i)).2.2.2.2
    A hsub hd x hx

theorem residualGap_exceptional_finite {D : Three} {I : Incidence D} (F : Skeleton I)
    (i : Fin 3) (hK : (residualClosure F i).Nontrivial) :
    {U : Set Plane | U ∈ residualGaps F i ∧ ∃ c : Placement, ∃ x ∈ I.marks c i,
      x ∈ closure U}.Finite := by
  classical
  let M : Finset Plane := I.marks .source i ∪ I.marks .target i
  have hm : (↑M : Set Plane).Finite := M.finite_toSet
  apply (hm.biUnion (fun x _ => residualGap_at_point_finite F i hK x)).subset
  rintro U ⟨hU, c, x, hx, hxU⟩
  have hxM : x ∈ M := by
    cases c
    · exact Finset.mem_union.mpr (Or.inl hx)
    · exact Finset.mem_union.mpr (Or.inr hx)
  exact mem_iUnion₂.mpr ⟨x, hxM, hU, hxU⟩

/-- A complete compact-gap match preserves the actual connected component
and its diameter. Only existence of one ordinary point and absence of
marks on the closed gap in the used placement are needed. -/
theorem residualGap_whole_match {D : Three} {I : Incidence D} {F : Skeleton I}
    (J : IncidenceGeometry I) (S : SkeletonCertificate F) (i : Fin 3)
    (hK : (residualClosure F i).Nontrivial)
    {U : Set Plane} (hU : U ∈ residualGaps F i) (c : Placement)
    (hu : ∀ x ∈ closure U, x ∉ I.marks c i)
    {p q : IntrinsicPoint D} (hp : p.owner = i) (hpU : p.point ∈ closure U)
    (h : Ordinary I c p q) :
    ∃ V ∈ residualGaps F q.owner,
      ordinaryTransport D c i q.owner '' U = V ∧
      ordinaryTransport D c i q.owner '' closure U = closure V ∧
      Metric.diam (closure V) = Metric.diam (closure U) := by
  obtain ⟨a, ha, has, hat, hopen⟩ := residualGap_actual_arc F i hK hU
  have hcl : closure U = a.carrier := by rw [← hopen, closure_arcOpen]
  let A : IntrinsicArc D := ⟨i, a, ha⟩
  let f := ordinaryTransport D c i q.owner
  have hm : ∀ (x : Plane) (hx : x ∈ a.carrier), ∃ s : IntrinsicPoint D,
      s.owner = q.owner ∧ s.point = f x ∧
      Ordinary I c ⟨i, x, ha hx⟩ s :=
    ordinary_whole_arc J A c (fun x hx => hu x (hcl.symm ▸ hx)) hp
      (hcl ▸ hpU) h
  let b := isometryArc f a
  have hbound : b.carrier ⊆ frontier (D.pieces q.owner) := by
    change (isometryArc f a).carrier ⊆ _
    rw [isometryArc_carrier]
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨s, hso, hsp, _⟩ := hm x hx
    rw [← hsp, ← hso]
    exact s.onBoundary
  have hpres (x : Plane) (hx : x ∈ a.carrier) :
      x ∈ residualClosure F i ↔ f x ∈ residualClosure F q.owner := by
    obtain ⟨s, hso, hsp, hrs⟩ := hm x hx
    have he := residualClosure_ordinary_iff J S hrs
    change x ∈ residualClosure F i ↔ s.point ∈ residualClosure F s.owner at he
    rw [hso, hsp] at he
    exact he
  have hbs : b.start ∈ residualClosure F q.owner :=
    (hpres a.start (arcEnd_mem a false)).mp has
  have hbt : b.finish ∈ residualClosure F q.owner :=
    (hpres a.finish (arcEnd_mem a true)).mp hat
  have hmiss : Disjoint (arcOpen b) (residualClosure F q.owner) := by
    apply Set.disjoint_left.mpr
    intro z hz hk
    change z ∈ arcOpen (isometryArc f a) at hz
    rw [isometryArc_open] at hz
    obtain ⟨x, hx, rfl⟩ := hz
    have hxK := (hpres x hx.1).mpr hk
    have hxU : x ∈ U := hopen ▸ hx
    obtain ⟨y, _, he⟩ := hU
    rw [he] at hxU
    exact (connectedComponentIn_subset _ _ hxU).2 hxK
  obtain ⟨z, hz⟩ := (Alpha.arc_upstream b).nonempty_diff
  let V := arcOpen b
  have hV : V ∈ residualGaps F q.owner :=
    ⟨z, ⟨hbound hz.1, fun hk => Set.disjoint_left.mp hmiss hz hk⟩,
      arcOpen_is_component (Alpha.jordanPieceTopology _ (D.jordan q.owner)).2.2.2.2
        b hbound hbs hbt hmiss hz⟩
  refine ⟨V, hV, ?_, ?_, ?_⟩
  · change f '' U = arcOpen (isometryArc f a)
    rw [isometryArc_open, hopen]
  · change f '' closure U = closure (arcOpen (isometryArc f a))
    rw [hcl, closure_arcOpen, isometryArc_carrier]
  · change Metric.diam (closure (arcOpen (isometryArc f a))) = Metric.diam (closure U)
    rw [closure_arcOpen, isometryArc_carrier, hcl, f.isometry.diam_image]

/-! ## v6: finite maximal straight carriers, independently of residual finiteness. -/

/-- Distinct maximal straight carrier keys on a Jordan boundary have
disjoint open parts. Relative openness supplies a second common point
whenever the open parts meet. -/
theorem maximalStraight_disjoint_open {D : Three} {a b : IntrinsicArc D}
    (ha : MaximalStraight a) (hb : MaximalStraight b) (ho : a.owner = b.owner)
    (hne : a.arc.carrier ≠ b.arc.carrier) :
    Disjoint (arcOpen a.arc) (arcOpen b.arc) := by
  apply Set.disjoint_left.mpr
  intro x hxa hxb
  obtain ⟨U, hU, he⟩ := arcOpen_relative_jordan
    (Alpha.jordanPieceTopology _ (D.jordan b.owner)).2.2.2.2 b.arc b.boundary
  have hxU : x ∈ U := (he ▸ hxb).2
  obtain ⟨y, hy, hyA⟩ : ∃ y : Plane, x ≠ y ∧ y ∈ a.arc.carrier := by
    by_cases h : x = a.arc.start
    · exact ⟨a.arc.finish, by rw [h]; exact Alpha.arc_start_ne_finish a.arc, arcEnd_mem a.arc true⟩
    · exact ⟨a.arc.start, h, arcEnd_mem a.arc false⟩
  have hc : Convex ℝ a.arc.carrier := by
    rw [ha.1]
    exact convex_segment (𝕜 := ℝ) _ _
  obtain ⟨z, hz, hsmall⟩ := short_segment U hU x y hxU hy
  have hza : z ∈ a.arc.carrier :=
    hc.segment_subset hxa.1 hyA (hsmall (right_mem_segment ℝ _ _)).1
  have hzU : z ∈ U := (hsmall (right_mem_segment ℝ _ _)).2
  have hzb : z ∈ b.arc.carrier := by
    have hfront : z ∈ frontier (D.pieces b.owner) := ho ▸ a.boundary hza
    have hm : z ∈ arcOpen b.arc := by rw [he]; exact ⟨hfront, hzU⟩
    exact hm.1
  exact hne (maximalStraight_same_of_overlap ha hb ho x z hz hxa.1 hza hxb.1 hzb).2

/-- Use the common Jordan packing theory on actual straight carrier keys.
The parameter type need not be finite a priori. -/
theorem finite_maximal_family_of_diam {D : Three} {σ : Type*}
    (A : σ → IntrinsicArc D) (hmax : ∀ s, MaximalStraight (A s))
    (hkey : Function.Injective (fun s => straightKey (A s)))
    (δ : ℝ) (hδ : 0 < δ) (hsize : ∀ s, δ ≤ Metric.diam (A s).arc.carrier) :
    Finite σ := by
  classical
  let W (i : Fin 3) := {s : σ // (A s).owner = i}
  have hW (i : Fin 3) : Finite (W i) := by
    refine finite_diam_arcs_in_jordan (Alpha.jordanPieceTopology _ (D.jordan i)).2.2.2.2
      (fun s : W i => (A s.val).arc) ?_ ?_ δ hδ ?_
    · intro s x hx
      rw [← s.property]
      exact (A s.val).boundary hx
    · intro s t hne
      have ho := s.property.trans t.property.symm
      apply maximalStraight_disjoint_open (hmax s.val) (hmax t.val) ho
      intro he
      exact hne (Subtype.ext (hkey ((straightKey_eq_iff _ _).mpr ⟨ho, he⟩)))
    · exact fun s => hsize s.val
  letI (i : Fin 3) : Finite (W i) := hW i
  let f : σ → Σ i : Fin 3, W i := fun s => ⟨(A s).owner, ⟨s, rfl⟩⟩
  exact Finite.of_injective f (fun s t h => congrArg (fun z : Σ i : Fin 3, W i => z.2.val) h)

/-- At a fixed actual intrinsic occurrence only finitely many maximal
straight carrier keys meet the point, including their endpoints. -/
theorem finite_maximal_keys_at_point {D : Three} (i : Fin 3) (x : Plane) :
    {k : Fin 3 × Set Plane | ∃ a : IntrinsicArc D, MaximalStraight a ∧
      straightKey a = k ∧ a.owner = i ∧ x ∈ a.arc.carrier}.Finite := by
  classical
  let W := {k : Fin 3 × Set Plane | ∃ a : IntrinsicArc D, MaximalStraight a ∧
      straightKey a = k ∧ a.owner = i ∧ x ∈ a.arc.carrier}
  change Finite W
  choose A hmax hkey ho hx using fun k : W => k.property
  apply finite_arcs_at_point_in_jordan (Alpha.jordanPieceTopology _ (D.jordan i)).2.2.2.2
    (fun k : W => (A k).arc) _ _ x hx
  · intro k z hz
    rw [← ho k]
    exact (A k).boundary hz
  · intro k l hne
    have hei := (ho k).trans (ho l).symm
    apply maximalStraight_disjoint_open (hmax k) (hmax l) hei
    intro he
    exact hne (Subtype.ext ((hkey k).symm.trans
      (((straightKey_eq_iff _ _).mpr ⟨hei, he⟩).trans (hkey l))))

/-- Actual marked maximal carriers are finite, independently of the
number of unmarked straight intervals of the Jordan curves. -/
theorem finite_marked_maximal_keys {D : Three} (I : Incidence D) :
    {k : Fin 3 × Set Plane | ∃ a : IntrinsicArc D, MaximalStraight a ∧
      MarkedArc I a ∧ straightKey a = k}.Finite := by
  classical
  have h := (marked_finite (D := D) (I := I)).biUnion
    (fun p _ => finite_maximal_keys_at_point (D := D) p.owner p.point)
  apply h.subset
  rintro k ⟨a, ha, ⟨c, x, hm, hx⟩, hk⟩
  let p : IntrinsicPoint D := ⟨a.owner, x, a.boundary hx⟩
  exact mem_iUnion₂.mpr ⟨p, ⟨c, hm⟩, a, ha, hk, rfl, hx⟩

/-- A segment containing two distinct points on the reference line has
a real interval representation on that same line. -/
theorem segment_on_common_line (x y p q : Plane) (hxy : x ≠ y)
    (hx : x ∈ segment ℝ p q) (hy : y ∈ segment ℝ p q) :
    ∃ u v : ℝ, (AffineMap.lineMap x y) '' segment ℝ u v = segment ℝ p q := by
  rw [segment_eq_image_lineMap] at hx hy
  obtain ⟨s, _, hs⟩ := hx
  obtain ⟨t, _, ht⟩ := hy
  have hst : s ≠ t := by
    intro he
    exact hxy (hs.symm.trans (he ▸ ht))
  let u := (0-s)/(t-s)
  let v := (1-s)/(t-s)
  have hu : AffineMap.lineMap x y u = p :=
    (line_reparam p q x y s t hs ht hst 0).trans (by simp)
  have hv : AffineMap.lineMap x y v = q :=
    (line_reparam p q x y s t hs ht hst 1).trans (by simp)
  exact ⟨u, v, by rw [image_segment, hu, hv]⟩

/-- A maximal straight carrier absorbs any connected interval on its
line meeting it at the reference point, provided the interval is locally
in the actual boundary wherever it meets the maximal carrier. This
compact connected-component argument is independent of incidence. -/
theorem maximalStraight_absorb_line {D : Three} (a : IntrinsicArc D)
    (ha : MaximalStraight a) (x y : Plane) (hxy : x ≠ y)
    (hxyA : segment ℝ x y ⊆ a.arc.carrier) (u v : ℝ)
    (h0 : (0 : ℝ) ∈ segment ℝ u v)
    (hlocal : ∀ z ∈ a.arc.carrier ∩ (AffineMap.lineMap x y '' segment ℝ u v),
      ∃ U : Set Plane, IsOpen U ∧ z ∈ U ∧
        (AffineMap.lineMap x y '' segment ℝ u v) ∩ U ⊆ frontier (D.pieces a.owner)) :
    AffineMap.lineMap x y '' segment ℝ u v ⊆ a.arc.carrier := by
  classical
  let K := frontier (D.pieces a.owner)
  let L : ℝ →ᵃ[ℝ] Plane := AffineMap.lineMap x y
  let P := (L : ℝ → Plane) ⁻¹' K
  let T := connectedComponentIn P 0
  let B := segment ℝ u v
  have hL : Function.Injective L := AffineMap.lineMap_injective ℝ hxy
  have hx : x ∈ a.arc.carrier := hxyA (left_mem_segment ℝ _ _)
  have hy : y ∈ a.arc.carrier := hxyA (right_mem_segment ℝ _ _)
  obtain ⟨l,r,hl,hr,hT⟩ := line_component_interval K
    (piece_frontier_compact D a.owner) x y hxy (hxyA.trans a.boundary)
  change T = Icc l r at hT
  have hTclosed : IsClosed T := hT.symm ▸ isClosed_Icc
  have hlr : l < r := by linarith
  have hcarrier : L '' T = a.arc.carrier := by
    obtain ⟨s,t,he⟩ := segment_on_common_line x y a.arc.start a.arc.finish hxy
      (ha.1 ▸ hx) (ha.1 ▸ hy)
    change L '' segment ℝ s t = _ at he
    rw [← ha.1] at he
    have hsub : segment ℝ s t ⊆ P := by
      intro z hz
      apply a.boundary
      rw [← he]
      exact ⟨z,hz,rfl⟩
    have hzero : (0 : ℝ) ∈ segment ℝ s t := by
      rw [← he] at hx
      obtain ⟨z,hz,hze⟩ := hx
      have hz0 : z = 0 := hL (hze.trans (by simp [L]))
      exact hz0 ▸ hz
    have hsegT : segment ℝ s t ⊆ T :=
      (by rw [segment_eq_uIcc]; exact isPreconnected_uIcc :
        IsPreconnected (segment ℝ s t)).subset_connectedComponentIn hzero hsub
    have hAT : a.arc.carrier ⊆ L '' T := by rw [← he]; exact image_mono hsegT
    have heT : L '' T = segment ℝ (L l) (L r) := by
      rw [hT, ← segment_eq_Icc hlr.le, image_segment]
    have hBnd : segment ℝ (L l) (L r) ⊆ K := by
      rw [← heT]
      rintro _ ⟨z,hz,rfl⟩
      exact connectedComponentIn_subset P 0 hz
    let b : IntrinsicArc D := ⟨a.owner, segmentArc (L l) (L r) (hL.ne hlr.ne),
      by rw [segmentArc_carrier]; exact hBnd⟩
    have hab : a.arc.carrier ⊆ b.arc.carrier := by
      change _ ⊆ (segmentArc (L l) (L r) (hL.ne hlr.ne)).carrier
      rw [segmentArc_carrier, ← heT]
      exact hAT
    have hEq := ha.2 b rfl (segmentArc_straight (L l) (L r) (hL.ne hlr.ne)) hab
    change a.arc.carrier = (segmentArc (L l) (L r) (hL.ne hlr.ne)).carrier at hEq
    rw [segmentArc_carrier, ← heT] at hEq
    exact hEq.symm
  have hnear (z : ↥(B ∩ T)) : ∃ U : Set ℝ, IsOpen U ∧ z.val ∈ U ∧
      ∀ w ∈ B, w ∈ U → w ∈ T := by
    have hz : L z.val ∈ a.arc.carrier := by
      rw [← hcarrier]
      exact ⟨z.val,z.property.2,rfl⟩
    obtain ⟨U,hU,hzU,hsub⟩ := hlocal (L z.val) ⟨hz,⟨z.val,z.property.1,rfl⟩⟩
    obtain ⟨δ,hδ,hball⟩ := Metric.isOpen_iff.mp
      (hU.preimage AffineMap.lineMap_continuous) z.val hzU
    refine ⟨Metric.ball z.val δ, Metric.isOpen_ball, Metric.mem_ball_self hδ, ?_⟩
    intro w hw hwball
    have hsegB : segment ℝ z.val w ⊆ B :=
      (convex_segment (𝕜 := ℝ) u v).segment_subset z.property.1 hw
    have hsegU : segment ℝ z.val w ⊆ Metric.ball z.val δ :=
      (convex_ball z.val δ).segment_subset (Metric.mem_ball_self hδ) hwball
    have hsegP : segment ℝ z.val w ⊆ P := by
      intro t ht
      exact hsub ⟨⟨t,hsegB ht,rfl⟩, hball (hsegU ht)⟩
    have hsegT := (by rw [segment_eq_uIcc]; exact isPreconnected_uIcc :
        IsPreconnected (segment ℝ z.val w)).subset_connectedComponentIn
          (left_mem_segment ℝ _ _) hsegP
    rw [← connectedComponentIn_eq z.property.2] at hsegT
    exact hsegT (right_mem_segment ℝ _ _)
  choose U hU hzU hmap using hnear
  let V := ⋃ z : ↥(B ∩ T), U z
  have hV : IsOpen V := isOpen_iUnion hU
  have hcov : B ⊆ V ∪ Tᶜ := by
    intro w hw
    by_cases ht : w ∈ T
    · exact Or.inl (mem_iUnion.mpr ⟨⟨w,hw,ht⟩,hzU ⟨w,hw,ht⟩⟩)
    · exact Or.inr ht
  have hVT : B ∩ V ⊆ T := by
    rintro w ⟨hw,hwV⟩
    obtain ⟨z,hz⟩ := mem_iUnion.mp hwV
    exact hmap z w hw hz
  have hzeroT : (0 : ℝ) ∈ T := by rw [hT]; exact ⟨hl,by linarith⟩
  have hall : B ⊆ T := by
    intro w hw
    by_contra hn
    have hzV : (0 : ℝ) ∈ V := (hcov h0).resolve_right (fun h => h hzeroT)
    have hB : IsPreconnected B := by
      change IsPreconnected (segment ℝ u v)
      rw [segment_eq_uIcc]
      exact isPreconnected_uIcc
    obtain ⟨z,hz,hzV,hzT⟩ := hB V Tᶜ hV hTclosed.isOpen_compl
      hcov ⟨0,h0,hzV⟩ ⟨w,hw,hn⟩
    exact hzT (hVT ⟨hz,hzV⟩)
  rw [← hcarrier]
  exact image_mono hall

theorem maximalStraight_absorb_segment {D : Three} (a : IntrinsicArc D)
    (ha : MaximalStraight a) (p q x y : Plane) (hxy : x ≠ y)
    (hxA : x ∈ a.arc.carrier) (hyA : y ∈ a.arc.carrier)
    (hxB : x ∈ segment ℝ p q) (hyB : y ∈ segment ℝ p q)
    (hlocal : ∀ z ∈ a.arc.carrier ∩ segment ℝ p q,
      ∃ U : Set Plane, IsOpen U ∧ z ∈ U ∧
        segment ℝ p q ∩ U ⊆ frontier (D.pieces a.owner)) :
    segment ℝ p q ⊆ a.arc.carrier := by
  obtain ⟨u,v,he⟩ := segment_on_common_line x y p q hxy hxB hyB
  have hL : Function.Injective (AffineMap.lineMap x y : ℝ → Plane) :=
    AffineMap.lineMap_injective ℝ hxy
  have h0 : (0 : ℝ) ∈ segment ℝ u v := by
    rw [← he] at hxB
    obtain ⟨z,hz,hze⟩ := hxB
    have hz0 : z = 0 := hL (hze.trans (by simp))
    exact hz0 ▸ hz
  have hc : Convex ℝ a.arc.carrier := by rw [ha.1]; exact convex_segment (𝕜 := ℝ) _ _
  rw [← he]
  exact maximalStraight_absorb_line a ha x y hxy (hc.segment_subset hxA hyA)
    u v h0 (by rw [he]; exact hlocal)

/-- Isometry images retain straightness of the actual carrier. -/
theorem isometryArc_straight (f : Plane ≃ᵢ Plane) (a : Arc)
    (ha : a.IsStraight) : (isometryArc f a).IsStraight := by
  change (isometryArc f a).carrier = segment ℝ (f a.start) (f a.finish)
  rw [isometryArc_carrier, ha, isometry_segment]

/-- On a positive overlap with an unmarked maximal carrier, the entire
carrier matches the other maximal carrier, even if the latter initially
is allowed to have marks. The reverse local chart at every common point
precludes a longer interval on the destination side. -/
theorem maximalStraight_whole_overlap {D : Three} {I : Incidence D}
    (J : IncidenceGeometry I) {a b : IntrinsicArc D} (ha : MaximalStraight a)
    (hb : MaximalStraight b) (hne : a.owner ≠ b.owner) (c : Placement)
    (hu : ∀ x ∈ a.arc.carrier, x ∉ I.marks c a.owner)
    (x y : Plane) (hxy : x ≠ y)
    (hxa : x ∈ arcPhysical c a) (hxb : x ∈ arcPhysical c b)
    (hya : y ∈ arcPhysical c a) (hyb : y ∈ arcPhysical c b) :
    ordinaryTransport D c a.owner b.owner '' a.arc.carrier = b.arc.carrier := by
  rw [arcPhysical_image] at hxa hxb hya hyb
  obtain ⟨s,hs,hsx⟩ := hxa
  obtain ⟨t,ht,htx⟩ := hxb
  obtain ⟨u,huA,huy⟩ := hya
  obtain ⟨v,hv,hvy⟩ := hyb
  let p : IntrinsicPoint D := ⟨a.owner,s,a.boundary hs⟩
  let q : IntrinsicPoint D := ⟨b.owner,t,b.boundary ht⟩
  have hpq : physical c p = physical c q := by
    rw [physical_eq_motion,physical_eq_motion]
    exact hsx.trans htx.symm
  have hOrd : Ordinary I c p q :=
    ⟨hne,hpq,hu s hs,fun h => hu s hs ((marks_match J hpq).mpr h)⟩
  let f := ordinaryTransport D c a.owner b.owner
  have hfs : f s = t := ordinaryTransport_point hOrd
  have hfu : f u = v := by
    apply (placementMotion D c b.owner).injective
    change placementMotion D c b.owner (ordinaryTransport D c a.owner b.owner u) = _
    rw [ordinaryTransport_actual]
    exact huy.trans hvy.symm
  have hsu : s ≠ u := fun h => hxy (hsx.symm.trans (h ▸ huy))
  have htv : t ≠ v := by
    simpa only [hfs,hfu] using f.injective.ne hsu
  have hm := ordinary_whole_arc J a c hu (p := p) (q := q) rfl hs hOrd
  have hfb : f '' a.arc.carrier ⊆ frontier (D.pieces b.owner) := by
    rintro _ ⟨w,hw,rfl⟩
    obtain ⟨z,hzo,hzp,_⟩ := hm w hw
    change z.owner = b.owner at hzo
    change z.point = f w at hzp
    rw [← hzp,← hzo]
    exact z.onBoundary
  have hseg : f '' a.arc.carrier = segment ℝ (f a.arc.start) (f a.arc.finish) := by
    rw [ha.1,isometry_segment]
  have hfsub : f '' a.arc.carrier ⊆ b.arc.carrier := by
    rw [hseg]
    apply maximalStraight_absorb_segment b hb _ _ t v htv ht hv
    · rw [← hseg,← hfs]; exact ⟨s,hs,rfl⟩
    · rw [← hseg,← hfu]; exact ⟨u,huA,rfl⟩
    · intro z hz
      refine ⟨univ,isOpen_univ,mem_univ _,?_⟩
      rw [← hseg]
      exact fun _ h => hfb h.1
  have hrevseg : f.symm '' b.arc.carrier =
      segment ℝ (f.symm b.arc.start) (f.symm b.arc.finish) := by
    rw [hb.1,isometry_segment]
  have hrevsub : f.symm '' b.arc.carrier ⊆ a.arc.carrier := by
    rw [hrevseg]
    apply maximalStraight_absorb_segment a ha _ _ s u hsu hs huA
    · rw [← hrevseg]; exact ⟨t,ht,by rw [← hfs]; exact f.symm_apply_apply s⟩
    · rw [← hrevseg]; exact ⟨v,hv,by rw [← hfu]; exact f.symm_apply_apply u⟩
    · intro z hz
      obtain ⟨w,hwo,hwp,hOrd'⟩ := hm z hz.1
      obtain ⟨U,hU,hwU,hmap⟩ := ordinary_intrinsic_neighborhood J (ordinary_symm hOrd')
      change w.owner = b.owner at hwo
      change w.point = f z at hwp
      have hback : ordinaryTransport D c w.owner a.owner = f.symm := by
        rw [hwo]
        apply ordinaryTransport_unique
        intro r
        have he := ordinaryTransport_actual D c a.owner b.owner (f.symm r)
        change placementMotion D c b.owner (f (f.symm r)) =
          placementMotion D c a.owner (f.symm r) at he
        rw [f.apply_symm_apply] at he
        exact he.symm
      refine ⟨f ⁻¹' U,hU.preimage f.continuous,by change f z ∈ U; rwa [← hwp],?_⟩
      rintro r ⟨hr,hrU⟩
      have hrB : f r ∈ b.arc.carrier := by
        rw [← hrevseg] at hr
        obtain ⟨k,hk,rfl⟩ := hr
        simpa only [f.apply_symm_apply] using hk
      have he := hmap (f r) (by rw [hwo]; exact b.boundary hrB) hrU
      change ordinaryTransport D c w.owner a.owner (f r) ∈ frontier (D.pieces a.owner) at he
      rw [hback,f.symm_apply_apply] at he
      exact he
  change f '' a.arc.carrier = b.arc.carrier
  apply Subset.antisymm hfsub
  intro z hz
  exact ⟨f.symm z,hrevsub ⟨z,hz,rfl⟩,f.apply_symm_apply z⟩

/-- If at least one end of an actual overlap is globally unmarked, its
diameter is preserved. This is stronger than preservation only between
two unmarked carriers. -/
theorem overlap_diam_of_unmarked {D : Three} {I : Incidence D}
    (J : IncidenceGeometry I) {a b : IntrinsicArc D} (h : StraightOverlap a b)
    (hu : ¬ MarkedArc I a ∨ ¬ MarkedArc I b) :
    Metric.diam a.arc.carrier = Metric.diam b.arc.carrier := by
  obtain ⟨ha,hb,hne,c,x,y,hxy,hxa,hxb,hya,hyb⟩ := h
  rcases hu with hu | hu
  · have he := maximalStraight_whole_overlap J ha hb hne c
      (fun z hz hm => hu ⟨c,z,hm,hz⟩) x y hxy hxa hxb hya hyb
    rw [← he,(ordinaryTransport D c a.owner b.owner).isometry.diam_image]
  · have he := maximalStraight_whole_overlap J hb ha hne.symm c
      (fun z hz hm => hu ⟨c,z,hm,hz⟩) x y hxy hxb hxa hyb hya
    rw [← he,(ordinaryTransport D c b.owner a.owner).isometry.diam_image]

/-- Every selected diameter comes from an actually marked maximal
carrier. No separate finite-neighbor hypothesis is required. -/
theorem reachable_diam_marked {D : Three} {I : Incidence D}
    (J : IncidenceGeometry I) {a : IntrinsicArc D} (ha : StraightReach I a) :
    ∃ b : IntrinsicArc D, MaximalStraight b ∧ MarkedArc I b ∧
      Metric.diam b.arc.carrier = Metric.diam a.arc.carrier := by
  obtain ⟨hmax,b,hb,hm,hpath⟩ := ha
  clear hmax
  induction hpath with
  | refl => exact ⟨b,hb,hm,rfl⟩
  | @tail z w _ hzw ih =>
    by_cases hw : MarkedArc I w
    · exact ⟨w,hzw.2.1,hw,rfl⟩
    · obtain ⟨m,hm,hmark,he⟩ := ih
      exact ⟨m,hm,hmark,he.trans (overlap_diam_of_unmarked J hzw (Or.inr hw))⟩

/-- The actual finite selected key set, using positive diameter fibres of
global Jordan packing and the finite set of marked keys. -/
theorem finite_straightKeys_actual {D : Three} {I : Incidence D}
    (J : IncidenceGeometry I) : (straightKeys I).Finite := by
  classical
  let M := {k : Fin 3 × Set Plane | ∃ a : IntrinsicArc D, MaximalStraight a ∧
    MarkedArc I a ∧ straightKey a = k}
  let V := (fun k : Fin 3 × Set Plane => Metric.diam k.2) '' M
  have hV : V.Finite := (finite_marked_maximal_keys I).image _
  have hpos (r : ℝ) (hr : r ∈ V) : 0 < r := by
    obtain ⟨k,⟨a,_,_,hk⟩,rfl⟩ := hr
    rw [← hk]
    change 0 < Metric.diam a.arc.carrier
    exact Metric.diam_pos ⟨a.arc.start,arcEnd_mem a.arc false,a.arc.finish,
      arcEnd_mem a.arc true,Alpha.arc_start_ne_finish a.arc⟩
      (Alpha.arc_upstream a.arc).isArc.isCompact.isBounded
  have hfiber (r : ℝ) (hr : r ∈ V) :
      {k : Fin 3 × Set Plane | k ∈ straightKeys I ∧ Metric.diam k.2 = r}.Finite := by
    let W := {k : Fin 3 × Set Plane | k ∈ straightKeys I ∧ Metric.diam k.2 = r}
    change Finite W
    choose A hA hkey using fun k : W => (show ∃ a : IntrinsicArc D, StraightReach I a ∧ straightKey a = k.val from k.property.1)
    refine finite_maximal_family_of_diam A (fun k => (hA k).1) ?_ r (hpos r hr) ?_
    · intro k l he
      exact Subtype.ext ((hkey k).symm.trans (he.trans (hkey l)))
    · intro k
      have he := k.property.2
      rw [← hkey k] at he
      exact he.ge
  apply (hV.biUnion hfiber).subset
  rintro k ⟨a,ha,rfl⟩
  obtain ⟨b,hb,hm,he⟩ := reachable_diam_marked J ha
  exact mem_iUnion₂.mpr ⟨Metric.diam a.arc.carrier,
    ⟨straightKey b,⟨b,hb,hm,rfl⟩,he⟩,⟨a,ha,rfl⟩,rfl⟩

/-- A planar affine line can be parametrized using either nonconstant
coordinate. This only uses the supporting line equation. -/
theorem lineMap_of_common_linear_level (a b d : ℝ) (x y z : Plane)
    (hne : a ≠ 0 ∨ b ≠ 0) (hxy : x ≠ y)
    (hx : Eta.lin a b x = d) (hy : Eta.lin a b y = d) (hz : Eta.lin a b z = d) :
    ∃ t : ℝ, AffineMap.lineMap x y t = z := by
  have hcoord (t : ℝ) (i : Fin 2) :
      (AffineMap.lineMap x y t) i = (1-t)*x i+t*y i := by
    rw [AffineMap.lineMap_apply_module]
    simp only [PiLp.add_apply,PiLp.smul_apply,smul_eq_mul]
  have hlevel (t : ℝ) : Eta.lin a b (AffineMap.lineMap x y t) = d := by
    simp only [Eta.lin] at hx hy ⊢
    rw [hcoord,hcoord]
    calc
      _ = (1-t)*(a*x 0+b*x 1)+t*(a*y 0+b*y 1) := by ring
      _ = d := by rw [hx,hy]; ring
  by_cases h0 : x 0 = y 0
  · have h1 : x 1 ≠ y 1 := by
      intro he
      apply hxy
      ext i
      fin_cases i <;> assumption
    have ha : a ≠ 0 := by
      intro he
      have hb := hne.resolve_left (fun h => h he)
      simp only [Eta.lin,he,zero_mul,zero_add] at hx hy
      exact h1 (mul_left_cancel₀ hb (hx.trans hy.symm))
    let t := (z 1-x 1)/(y 1-x 1)
    have ht : (AffineMap.lineMap x y t) 1 = z 1 := by
      rw [hcoord]
      dsimp [t]
      field_simp [sub_ne_zero.mpr (Ne.symm h1)]
      ring
    have hh := hlevel t
    simp only [Eta.lin] at hh hz
    rw [ht] at hh
    have ht0 : (AffineMap.lineMap x y t) 0 = z 0 :=
      mul_left_cancel₀ ha (by linarith only [hh,hz])
    refine ⟨t,?_⟩
    ext i
    fin_cases i <;> assumption
  · have hb : b ≠ 0 := by
      intro he
      have ha := hne.resolve_right (fun h => h he)
      simp only [Eta.lin,he,zero_mul,add_zero] at hx hy
      exact h0 (mul_left_cancel₀ ha (hx.trans hy.symm))
    let t := (z 0-x 0)/(y 0-x 0)
    have ht : (AffineMap.lineMap x y t) 0 = z 0 := by
      rw [hcoord]
      dsimp [t]
      field_simp [sub_ne_zero.mpr (Ne.symm h0)]
      ring
    have hh := hlevel t
    simp only [Eta.lin] at hh hz
    rw [ht] at hh
    have ht1 : (AffineMap.lineMap x y t) 1 = z 1 :=
      mul_left_cancel₀ hb (by linarith only [hh,hz])
    refine ⟨t,?_⟩
    ext i
    fin_cases i <;> assumption

theorem lin_lineMap (a b : ℝ) (x y : Plane) (t : ℝ) :
    Eta.lin a b (AffineMap.lineMap x y t) =
      (1-t)*Eta.lin a b x+t*Eta.lin a b y := by
  rw [AffineMap.lineMap_apply_module]
  simp only [Eta.lin,PiLp.add_apply,PiLp.smul_apply,smul_eq_mul]
  ring

/-- Each supporting line active at an outer boundary point contains a
true marked polygon corner. This is the only polygon-specific input
to the following exterior reachability argument. -/
theorem outer_supporting_corner (c : Placement) {x : Plane}
    (hx : x ∈ frontier (outerRegion c)) :
    ∃ a b d : ℝ, (a ≠ 0 ∨ b ≠ 0) ∧ outerRegion c ⊆ Eta.lo a b d ∧
      Eta.lin a b x = d ∧ ∃ z : Plane, z ∈ outerRegion c ∧ OuterCorner c z ∧
        Eta.lin a b z = d := by
  cases c with
  | source =>
    let a : Fin 3 → ℝ := ![0,-Real.sqrt 3,Real.sqrt 3]
    let b : Fin 3 → ℝ := ![-1,1,1]
    let d : Fin 3 → ℝ := ![0,0,2*Real.sqrt 3]
    have hK : triangle = ⋂ j, Eta.lo (a j) (b j) (d j) := by
      ext z
      rw [mem_iInter]
      change (0 ≤ z 1 ∧ z 1 ≤ Real.sqrt 3*z 0 ∧
        z 1 ≤ Real.sqrt 3*(2-z 0)) ↔ ∀ j, Eta.lin (a j) (b j) z ≤ d j
      constructor
      · intro hz j
        fin_cases j <;> simp [a,b,d,Eta.lin] <;> linarith [hz.1,hz.2.1,hz.2.2]
      · intro hz
        have h0 := hz 0
        have h1 := hz 1
        have h2 := hz 2
        simp [a,b,d,Eta.lin] at h0 h1 h2
        exact ⟨by linarith,by linarith,by linarith⟩
    obtain ⟨j,hj⟩ := Alpha.frontier_active_halfspace a b d hK hx
    refine ⟨a j,b j,d j,?_,?_,hj,?_⟩
    · right
      fin_cases j <;> norm_num [b]
    · change triangle ⊆ _
      rw [hK]
      intro z hz
      exact mem_iInter.mp hz j
    · fin_cases j
      · refine ⟨Alpha.triangleCorner 0,Alpha.triangleCorner_mem _,?_,?_⟩
        · norm_num [OuterCorner,Alpha.triangleCorner]
        · norm_num [a,b,d,Eta.lin,Alpha.triangleCorner]
      · refine ⟨Alpha.triangleCorner 0,Alpha.triangleCorner_mem _,?_,?_⟩
        · norm_num [OuterCorner,Alpha.triangleCorner]
        · norm_num [a,b,d,Eta.lin,Alpha.triangleCorner]
      · refine ⟨Alpha.triangleCorner 1,Alpha.triangleCorner_mem _,?_,?_⟩
        · norm_num [OuterCorner,Alpha.triangleCorner]
        · change Real.sqrt 3 * 2 + 1 * 0 = 2 * Real.sqrt 3
          ring
  | target =>
    let s := equalAreaSide
    let a : Fin 4 → ℝ := ![-1,1,0,0]
    let b : Fin 4 → ℝ := ![0,0,-1,1]
    let d : Fin 4 → ℝ := ![0,s,0,s]
    have hK : square s = ⋂ j, Eta.lo (a j) (b j) (d j) := by
      ext z
      rw [mem_iInter]
      change (0 ≤ z 0 ∧ z 0 ≤ s ∧ 0 ≤ z 1 ∧ z 1 ≤ s) ↔
        ∀ j, Eta.lin (a j) (b j) z ≤ d j
      constructor
      · intro hz j
        fin_cases j <;> simp [a,b,d,Eta.lin] <;>
          linarith [hz.1,hz.2.1,hz.2.2.1,hz.2.2.2]
      · intro hz
        have h0 := hz 0
        have h1 := hz 1
        have h2 := hz 2
        have h3 := hz 3
        simp [a,b,d,Eta.lin] at h0 h1 h2 h3
        exact ⟨by linarith,by linarith,by linarith,by linarith⟩
    obtain ⟨j,hj⟩ := Alpha.frontier_active_halfspace a b d hK hx
    have hs : 0 < s := Eta.s_pos
    have hm (u v : ℝ) (hu : 0 ≤ u ∧ u ≤ s) (hv : 0 ≤ v ∧ v ≤ s) :
        Eta.point u v ∈ square s := by
      simpa only [square,mem_setOf_eq,Eta.point_zero,Eta.point_one] using
        And.intro hu.1 (And.intro hu.2 hv)
    have h0 : 0 ≤ (0 : ℝ) ∧ 0 ≤ s := ⟨le_rfl,hs.le⟩
    have h1 : 0 ≤ s ∧ s ≤ s := ⟨hs.le,le_rfl⟩
    refine ⟨a j,b j,d j,?_,?_,hj,?_⟩
    · fin_cases j <;> norm_num [a,b]
    · change square s ⊆ _
      rw [hK]
      intro z hz
      exact mem_iInter.mp hz j
    · fin_cases j
      · exact ⟨Eta.point 0 0,hm _ _ h0 h0,
          by simp [OuterCorner,Eta.point_zero,Eta.point_one],
          by simp [a,b,d,Eta.lin]⟩
      · exact ⟨Eta.point s 0,hm _ _ h1 h0,
          by simp [OuterCorner,s,Eta.point_zero,Eta.point_one],
          by simp [a,b,d,Eta.lin]⟩
      · exact ⟨Eta.point 0 0,hm _ _ h0 h0,
          by simp [OuterCorner,Eta.point_zero,Eta.point_one],
          by simp [a,b,d,Eta.lin]⟩
      · exact ⟨Eta.point 0 s,hm _ _ h0 h1,
          by simp [OuterCorner,s,Eta.point_zero,Eta.point_one],
          by simp [a,b,d,Eta.lin]⟩

/-- Isometries preserve affine line parameters, not just segment sets. -/
theorem isometry_lineMap_actual (f : Plane ≃ᵢ Plane) (x y : Plane) (t : ℝ) :
    f (AffineMap.lineMap x y t) = AffineMap.lineMap (f x) (f y) t := by
  let A := f.toRealAffineIsometryEquiv.toAffineEquiv.toAffineMap
  exact A.apply_lineMap x y t

/-- Any maximal carrier containing an actual nondegenerate exterior
interval is marked. Continue the supporting line to a polygon corner:
if the carrier has no mark, the sole-owner local chart forces it to
absorb that entire interval, including the corner. -/
theorem exterior_maximal_marked {D : Three} {I : Incidence D}
    (J : IncidenceGeometry I) (c : Placement) (a e : IntrinsicArc D)
    (ha : MaximalStraight a) (he : e.arc.IsStraight) (ho : e.owner = a.owner)
    (hsub : e.arc.carrier ⊆ a.arc.carrier)
    (hext : arcPhysical c e ⊆ frontier (outerRegion c)) : MarkedArc I a := by
  classical
  by_contra hn
  let f := placementMotion D c a.owner
  let x := e.arc.start
  let y := e.arc.finish
  have hxy : x ≠ y := Alpha.arc_start_ne_finish e.arc
  have hsegA : segment ℝ x y ⊆ a.arc.carrier := by
    change segment ℝ e.arc.start e.arc.finish ⊆ _
    rw [← he]
    exact hsub
  have hext' : segment ℝ (f x) (f y) ⊆ frontier (outerRegion c) := by
    rw [← isometry_segment]
    change f '' segment ℝ e.arc.start e.arc.finish ⊆ _
    rw [← he]
    change placementMotion D c a.owner '' e.arc.carrier ⊆ _
    rw [← ho, ← arcPhysical_image]
    exact hext
  let m := AffineMap.lineMap (f x) (f y) (1/2 : ℝ)
  have hm : m ∈ frontier (outerRegion c) := hext' (lineMap_mem_segment ℝ _ _ (by norm_num))
  obtain ⟨A,B,d,hAB,hhalf,hlevel,z,hz,hcorner,hzlevel⟩ := outer_supporting_corner c hm
  have hxK : f x ∈ outerRegion c := (Alpha.outerClosed D c).closure_eq.le
    (frontier_subset_closure (hext' (left_mem_segment ℝ _ _)))
  have hyK : f y ∈ outerRegion c := (Alpha.outerClosed D c).closure_eq.le
    (frontier_subset_closure (hext' (right_mem_segment ℝ _ _)))
  have hxle : Eta.lin A B (f x) ≤ d := hhalf hxK
  have hyle : Eta.lin A B (f y) ≤ d := hhalf hyK
  change Eta.lin A B (AffineMap.lineMap (f x) (f y) (1/2 : ℝ)) = d at hlevel
  rw [lin_lineMap] at hlevel
  have hxlevel : Eta.lin A B (f x) = d := by linarith only [hxle,hyle,hlevel]
  have hylevel : Eta.lin A B (f y) = d := by linarith only [hxle,hyle,hlevel]
  obtain ⟨t,ht⟩ := lineMap_of_common_linear_level A B d (f x) (f y) z
    hAB (f.injective.ne hxy) hxlevel hylevel hzlevel
  let L : ℝ →ᵃ[ℝ] Plane := AffineMap.lineMap x y
  have hfz : f (L t) = z := (isometry_lineMap_actual f x y t).trans ht
  have hB : f '' (L '' segment ℝ (0 : ℝ) t) ⊆ frontier (outerRegion c) := by
    have hEq : L '' segment ℝ (0 : ℝ) t = segment ℝ x (L t) := by
      rw [image_segment]
      simp [L]
    rw [hEq,isometry_segment,hfz]
    have hconv : Convex ℝ (outerRegion c) := by
      cases c
      · exact Eta.audited_triangle_convex
      · exact Eta.audited_square_convex _
    exact Alpha.supporting_face_segment hconv hhalf hAB hxK hz hxlevel hzlevel
  have hfill : L '' segment ℝ (0 : ℝ) t ⊆ a.arc.carrier := by
    apply maximalStraight_absorb_line a ha x y hxy hsegA 0 t (left_mem_segment ℝ _ _)
    intro w hw
    let p : IntrinsicPoint D := ⟨a.owner,w,a.boundary hw.1⟩
    have hwp : physical c p ∈ frontier (outerRegion c) := by
      rw [physical_eq_motion]
      exact hB ⟨w,hw.2,rfl⟩
    have hmark : ¬ ActualMark D c (physical c p) :=
      fun h => hn ⟨c,w,(J.markExact c p).mpr h,hw.1⟩
    obtain ⟨ρ,hρ,_,hnear⟩ := Alpha.exterior_sole_owner_near hwp (J.actualBoundary c p)
      (fun h => hmark (Or.inr (Or.inl h)))
    refine ⟨f ⁻¹' Metric.ball (physical c p) ρ,
      Metric.isOpen_ball.preimage f.continuous,?_,?_⟩
    · change f w ∈ Metric.ball (physical c p) ρ
      rw [physical_eq_motion]
      exact Metric.mem_ball_self hρ
    · rintro v ⟨hv,hvU⟩
      apply (placed_frontier_iff D c a.owner v).mp
      exact hnear ⟨hB ⟨v,hv,rfl⟩,hvU⟩
  have htA : L t ∈ a.arc.carrier := hfill ⟨t,right_mem_segment ℝ _ _,rfl⟩
  let p : IntrinsicPoint D := ⟨a.owner,L t,a.boundary htA⟩
  have hphys : physical c p = z := by rw [physical_eq_motion]; exact hfz
  exact hn ⟨c,L t,(J.markExact c p).mpr (Or.inl (hphys.symm ▸ hcorner)),htA⟩

theorem exterior_straight_reachable {D : Three} {I : Incidence D}
    (J : IncidenceGeometry I) (c : Placement) (p : IntrinsicPoint D)
    (hp : ExteriorStraight c p) :
    ∃ a : IntrinsicArc D, StraightReach I a ∧ a.owner = p.owner ∧ p.point ∈ a.arc.carrier := by
  obtain ⟨e,heo,he,hpE,hext⟩ := hp
  obtain ⟨a,ha,hao,hsub⟩ := maximalStraight_extension e he
  have hm := exterior_maximal_marked J c a e ha he hao.symm hsub hext
  exact ⟨a,⟨ha,a,ha,hm,Relation.ReflTransGen.refl⟩,hao.trans heo,hsub hpE⟩

/-- The actual certified skeleton: all selected maximal keys are finite,
seeds and residual are exactly the actual marked reachability sets.
No residual-finiteness or recurrence premise is used. -/
theorem certifiedSkeleton : CertifiedSkeletonConstruction := by
  intro D I J
  exact skeleton_of_finite_keys_outer J (finite_straightKeys_actual J)
    (exterior_straight_reachable J)


/-- An entire compact, globally unmarked ordinary carrier admits one
uniform metric neighborhood for its prescribed matching placement. -/
theorem compact_ordinary_neighborhood {D : Three} {I : Incidence D}
    (J : IncidenceGeometry I) (c : Placement) (i j : Fin 3) {K : Set Plane}
    (hK : IsCompact K) (hb : K ⊆ frontier (D.pieces i))
    (hm : ∀ x ∈ K, ∀ d : Placement, x ∉ I.marks d i)
    (hord : ∀ (x : Plane) (hx : x ∈ K), ∃ q : IntrinsicPoint D,
        q.owner = j ∧ Ordinary I c ⟨i,x,hb hx⟩ q) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ p : IntrinsicPoint D, p.owner = i →
      p.point ∈ Metric.thickening δ K →
      ¬ Marked I p ∧ ∃ q : IntrinsicPoint D, q.owner = j ∧
        q.point = ordinaryTransport D c i j p.point ∧ Ordinary I c p q := by
  classical
  have hloc (x : K) : ∃ U : Set Plane, IsOpen U ∧ x.val ∈ U ∧
      ∀ p : IntrinsicPoint D, p.owner = i → p.point ∈ U →
        ¬ Marked I p ∧ ∃ q : IntrinsicPoint D, q.owner = j ∧
          q.point = ordinaryTransport D c i j p.point ∧ Ordinary I c p q := by
    obtain ⟨q,hqo,hOrd⟩ := hord x.val x.property
    obtain ⟨V,hV,hxV,hchart⟩ := ordinary_chart_at J hOrd
    let U := V ∩ (↑(I.marks .source i) : Set Plane)ᶜ ∩
      (↑(I.marks .target i) : Set Plane)ᶜ
    have hU : IsOpen U :=
      (hV.inter (I.marks .source i).finite_toSet.isClosed.isOpen_compl).inter
        (I.marks .target i).finite_toSet.isClosed.isOpen_compl
    refine ⟨U,hU,⟨⟨hxV,hm x.val x.property .source⟩,hm x.val x.property .target⟩,?_⟩
    intro p hp hpU
    refine ⟨?_,?_⟩
    · rintro ⟨d,hd⟩
      rw [hp] at hd
      cases d
      · exact hpU.1.2 hd
      · exact hpU.2 hd
    · obtain ⟨s,hso,hsp,hOrd'⟩ := hchart p hp hpU.1.1
      change s.point = ordinaryTransport D c i q.owner p.point at hsp
      rw [hqo] at hsp
      exact ⟨s,hso.trans hqo,hsp,hOrd'⟩
  choose U hU hxU hchart using hloc
  let V := ⋃ x : K, U x
  have hV : IsOpen V := isOpen_iUnion hU
  have hsub : K ⊆ V := fun x hx => mem_iUnion.mpr ⟨⟨x,hx⟩,hxU ⟨x,hx⟩⟩
  obtain ⟨δ,hδ,hthick⟩ := hK.exists_thickening_subset_open hV hsub
  refine ⟨δ,hδ,?_⟩
  intro p hp hpK
  obtain ⟨x,hx⟩ := mem_iUnion.mp (hthick hpK)
  exact hchart x p hp hx

/-- Finite invariant compact whole-match families are separated from the
residual closure. The same positive metric thickening works for every
carrier in both placements. No finite-order isometry premise is needed. -/
theorem finite_whole_family_misses_residualClosure
    {D : Three} {I : Incidence D} {F : Skeleton I}
    (J : IncidenceGeometry I) (S : SkeletonCertificate F)
    {σ : Type*} [Finite σ] (owner : σ → Fin 3) (C : σ → Set Plane)
    (hcompact : ∀ s, IsCompact (C s))
    (hb : ∀ s, C s ⊆ frontier (D.pieces (owner s)))
    (hm : ∀ s x, x ∈ C s → ∀ c : Placement, x ∉ I.marks c (owner s))
    (hmatch : ∀ s c, ∃ t,
      owner s ≠ owner t ∧ ordinaryTransport D c (owner s) (owner t) '' C s = C t)
    (s₀ : σ) : Disjoint (C s₀) (residualClosure F (owner s₀)) := by
  classical
  letI : Fintype σ := Fintype.ofFinite σ
  letI : Nonempty σ := ⟨s₀⟩
  choose target hne hwhole using hmatch
  have hlocal (s : σ) (c : Placement) : ∃ δ : ℝ, 0 < δ ∧
      ∀ p : IntrinsicPoint D, p.owner = owner s →
        p.point ∈ Metric.thickening δ (C s) →
        ¬ Marked I p ∧ ∃ q : IntrinsicPoint D, q.owner = owner (target s c) ∧
          q.point = ordinaryTransport D c (owner s) (owner (target s c)) p.point ∧
          Ordinary I c p q := by
    apply compact_ordinary_neighborhood J c (owner s) (owner (target s c))
      (hcompact s) (hb s) (hm s)
    intro x hx
    let f := ordinaryTransport D c (owner s) (owner (target s c))
    have hfx : f x ∈ C (target s c) := by
      rw [← hwhole s c]
      exact ⟨x,hx,rfl⟩
    let q : IntrinsicPoint D := ⟨owner (target s c),f x,hb _ hfx⟩
    refine ⟨q,rfl,hne s c,?_,hm s x hx c,hm (target s c) (f x) hfx c⟩
    rw [physical_eq_motion,physical_eq_motion]
    exact (ordinaryTransport_actual D c (owner s) (owner (target s c)) x).symm
  choose R hR hN using hlocal
  obtain ⟨δ,hδ,hmin⟩ := Alpha.finite_common_radius
    (fun s => min (R s .source) (R s .target))
    (fun s => lt_min (hR s .source) (hR s .target))
  have hle (s : σ) (c : Placement) : δ ≤ R s c := by
    cases c
    · exact (hmin s).trans (min_le_left _ _)
    · exact (hmin s).trans (min_le_right _ _)
  let U : Set (IntrinsicPoint D) := {p | ∃ s, p.owner = owner s ∧
    p.point ∈ Metric.thickening δ (C s)}
  have hunmarked : ∀ p ∈ U, ¬ Marked I p := by
    rintro p ⟨s,ho,hp⟩
    exact (hN s .source p ho (Metric.thickening_mono (hle s .source) _ hp)).1
  have hpaired : ∀ p ∈ U, ∀ c : Placement, ∃ q ∈ U, Ordinary I c p q := by
    rintro p ⟨s,ho,hp⟩ c
    obtain ⟨_,q,hqo,hqp,hOrd⟩ :=
      hN s c p ho (Metric.thickening_mono (hle s c) _ hp)
    obtain ⟨z,hz,hd⟩ := Metric.mem_thickening_iff.mp hp
    let f := ordinaryTransport D c (owner s) (owner (target s c))
    have hfz : f z ∈ C (target s c) := by
      rw [← hwhole s c]
      exact ⟨z,hz,rfl⟩
    refine ⟨q,⟨target s c,hqo,Metric.mem_thickening_iff.mpr ⟨f z,hfz,?_⟩⟩,hOrd⟩
    rw [hqp]
    change dist (f p.point) (f z) < δ
    rwa [f.isometry.dist_eq]
  apply Set.disjoint_left.mpr
  intro x hx hk
  unfold residualClosure at hk
  obtain ⟨y,⟨p,hp,ho,he⟩,hd⟩ := Metric.mem_closure_iff.mp hk δ hδ
  have hpU : p ∈ U := ⟨s₀,ho,Metric.mem_thickening_iff.mpr ⟨x,hx,by
    rw [← he,dist_comm]
    exact hd⟩⟩
  exact residual_misses_ordinary_pocket J S U hunmarked hpaired hpU hp

/-- Every unmarked occurrence of the residual closure has an ordinary
partner: a sole-owner exterior neighborhood would consist of straight
germs and hence miss that closure. -/
theorem residualClosure_unmarked_not_exterior {D : Three} {I : Incidence D}
    {F : Skeleton I} (J : IncidenceGeometry I) (S : SkeletonCertificate F)
    (c : Placement) (p : IntrinsicPoint D)
    (hk : p.point ∈ residualClosure F p.owner)
    (hm : p.point ∉ I.marks c p.owner) :
    physical c p ∉ frontier (outerRegion c) := by
  intro hext
  obtain ⟨ρ,hρ,hnear,_⟩ := Alpha.exterior_sole_owner_near hext (J.actualBoundary c p)
    (fun h => hm ((J.markExact c p).mpr (Or.inr (Or.inl h))))
  let f := placementMotion D c p.owner
  let U := f ⁻¹' Metric.ball (physical c p) ρ ∩
    (↑(I.marks c p.owner) : Set Plane)ᶜ
  have hU : IsOpen U := (Metric.isOpen_ball.preimage f.continuous).inter
    (I.marks c p.owner).finite_toSet.isClosed.isOpen_compl
  have hpU : p.point ∈ U := ⟨by
    change f p.point ∈ Metric.ball (physical c p) ρ
    rw [physical_eq_motion]
    exact Metric.mem_ball_self hρ,hm⟩
  apply residualClosure_misses_straight_neighborhood S p.owner hU hpU ?_ hk
  intro q hqo hqU
  have hqball : physical c q ∈ Metric.ball (physical c p) ρ := by
    rw [physical_eq_motion,hqo]
    exact hqU.1
  have hfront : physical c q ∈ frontier (D.placed c p.owner) := by
    rw [← hqo]
    exact (mem_actualOwners D c (physical c q) q.owner).mp (J.actualBoundary c q)
  have hqouter := Alpha.placedSubset D c p.owner
    (placed_frontier_subset D c p.owner hfront)
  have hnotint : physical c q ∉ interior (outerRegion c) := by
    intro hi
    have hsub : interior (outerRegion c) ∩ Metric.ball (physical c p) ρ ⊆
        D.placed c p.owner := fun z hz => hnear ⟨interior_subset hz.1,hz.2⟩
    exact hfront.2 (interior_maximal hsub (isOpen_interior.inter Metric.isOpen_ball)
      ⟨hi,hqball⟩)
  have hmark : q.point ∉ I.marks c q.owner := by rw [hqo]; exact hqU.2
  exact outerCovered_requiresStraightGerm S c q
    (Alpha.unmarkedExteriorStraight J c q hmark ⟨subset_closure hqouter,hnotint⟩)

theorem ordinary_exists_of_not_exterior {D : Three} {I : Incidence D}
    (J : IncidenceGeometry I) (c : Placement) (p : IntrinsicPoint D)
    (hm : p.point ∉ I.marks c p.owner)
    (hext : physical c p ∉ frontier (outerRegion c)) :
    ∃ q : IntrinsicPoint D, Ordinary I c p q := by
  have hp := (mem_actualOwners D c (physical c p) p.owner).mp (J.actualBoundary c p)
  have ho := Alpha.placedSubset D c p.owner (placed_frontier_subset D c p.owner hp)
  have hi : physical c p ∈ interior (outerRegion c) := by
    by_contra hn
    exact hext ⟨subset_closure ho,hn⟩
  obtain ⟨j,hjne,hj⟩ := Alpha.interior_boundary_other_owner (J.actualBoundary c p) hi
  obtain ⟨q,hqo,hqp⟩ := J.allPlacedBoundary c (physical c p) j hj
  exact ⟨q,fun h => hjne (hqo.symm.trans h.symm),hqp.symm,hm,
    fun h => hm ((marks_match J hqp.symm).mpr h)⟩

/-- Every closed gap unmarked in the chosen placement has an actual
whole-gap match. Both distinct endpoints transport into the target
residual closure, so the target remains in the nontrivial-closure class. -/
theorem residualGap_nonexceptional_match {D : Three} {I : Incidence D} {F : Skeleton I}
    (J : IncidenceGeometry I) (S : SkeletonCertificate F) (i : Fin 3)
    (hK : (residualClosure F i).Nontrivial)
    {U : Set Plane} (hU : U ∈ residualGaps F i) (c : Placement)
    (hu : ∀ x ∈ closure U, x ∉ I.marks c i) :
    ∃ j : Fin 3, ∃ V ∈ residualGaps F j, i ≠ j ∧
      (residualClosure F j).Nontrivial ∧
      ordinaryTransport D c i j '' closure U = closure V ∧
      Metric.diam (closure V) = Metric.diam (closure U) := by
  obtain ⟨a,ha,has,hat,hopen⟩ := residualGap_actual_arc F i hK hU
  have hcl : closure U = a.carrier := by rw [← hopen,closure_arcOpen]
  let A : IntrinsicArc D := ⟨i,a,ha⟩
  let p : IntrinsicPoint D := ⟨i,a.start,ha (arcEnd_mem a false)⟩
  have hpU : p.point ∈ closure U := by rw [hcl]; exact arcEnd_mem a false
  have hpmark : p.point ∉ I.marks c p.owner := hu p.point hpU
  obtain ⟨q,hOrd⟩ := ordinary_exists_of_not_exterior J c p hpmark
    (residualClosure_unmarked_not_exterior J S c p has hpmark)
  obtain ⟨V,hV,_,hwhole,hdiam⟩ := residualGap_whole_match J S i hK hU c hu rfl hpU hOrd
  let f := ordinaryTransport D c i q.owner
  have hm := ordinary_whole_arc J A c (fun x hx => hu x (hcl.symm ▸ hx))
    (p := p) (q := q) rfl (arcEnd_mem a false) hOrd
  have hcarry (x : Plane) (hx : x ∈ a.carrier) (hk : x ∈ residualClosure F i) :
      f x ∈ residualClosure F q.owner := by
    obtain ⟨z,hzo,hzp,hOrd'⟩ := hm x hx
    change z.point = f x at hzp
    rw [← hzp,← hzo]
    exact residualClosure_forward J S hOrd' hk
  refine ⟨q.owner,V,hV,hOrd.1,?_,hwhole,hdiam⟩
  exact ⟨f a.start,hcarry _ (arcEnd_mem a false) has,
    f a.finish,hcarry _ (arcEnd_mem a true) hat,f.injective.ne (Alpha.arc_start_ne_finish a)⟩

/-- Owner-tagged actual gaps with nontrivial closure and a fixed diameter. -/
def gapDiameterFibre {D : Three} {I : Incidence D} (F : Skeleton I) (r : ℝ) :
    Set (Fin 3 × Set Plane) :=
  {k | k.2 ∈ residualGaps F k.1 ∧ (residualClosure F k.1).Nontrivial ∧
    Metric.diam (closure k.2) = r}

theorem gapDiameterFibre_finite {D : Three} {I : Incidence D} (F : Skeleton I)
    (r : ℝ) (hr : 0 < r) : (gapDiameterFibre F r).Finite := by
  classical
  let W (i : Fin 3) := {U : Set Plane | U ∈ residualGaps F i ∧
    (residualClosure F i).Nontrivial ∧ Metric.diam (closure U) = r}
  have hW (i : Fin 3) : (W i).Finite := by
    by_cases hi : (residualClosure F i).Nontrivial
    · exact (residualGap_large_finite F i hi r hr).subset
        (fun U h => ⟨h.1,h.2.2.ge⟩)
    · exact Set.finite_empty.subset (fun U h => (hi h.2.1).elim)
  letI (i : Fin 3) : Fintype (W i) := (hW i).fintype
  let f : gapDiameterFibre F r → Σ i : Fin 3, W i :=
    fun k => ⟨k.val.1,⟨k.val.2,k.property⟩⟩
  exact Finite.of_injective f (fun k l h =>
    Subtype.ext (congrArg (fun z : Σ i : Fin 3, W i => (z.1,z.2.val)) h))

def exceptionalGapDiameters {D : Three} {I : Incidence D} (F : Skeleton I) : Set ℝ :=
  {r | ∃ (i : Fin 3) (U : Set Plane), U ∈ residualGaps F i ∧
    (residualClosure F i).Nontrivial ∧
    (∃ c : Placement, ∃ x ∈ I.marks c i, x ∈ closure U) ∧
    Metric.diam (closure U) = r}

theorem exceptionalGapDiameters_finite {D : Three} {I : Incidence D} (F : Skeleton I) :
    (exceptionalGapDiameters F).Finite := by
  classical
  let E (i : Fin 3) := {U : Set Plane | U ∈ residualGaps F i ∧
    (residualClosure F i).Nontrivial ∧ ∃ c : Placement, ∃ x ∈ I.marks c i, x ∈ closure U}
  have hE (i : Fin 3) : (E i).Finite := by
    by_cases hi : (residualClosure F i).Nontrivial
    · exact (residualGap_exceptional_finite F i hi).subset (fun U h => ⟨h.1,h.2.2⟩)
    · exact Set.finite_empty.subset (fun U h => (hi h.2.1).elim)
  have hfin := (Set.finite_univ (α := Fin 3)).biUnion
    (fun i _ => (hE i).image (fun U : Set Plane => Metric.diam (closure U)))
  apply hfin.subset
  rintro r ⟨i,U,hU,hi,hmark,hr⟩
  exact mem_iUnion₂.mpr ⟨i,mem_univ _,U,⟨hU,hi,hmark⟩,hr⟩

/-- No phase or finite-order return is needed: a diameter not represented
by an exceptional gap would itself give a finite invariant pocket. -/
theorem gap_diameter_exceptional {D : Three} {I : Incidence D} {F : Skeleton I}
    (J : IncidenceGeometry I) (S : SkeletonCertificate F) (i : Fin 3)
    (hi : (residualClosure F i).Nontrivial) {U : Set Plane}
    (hU : U ∈ residualGaps F i) :
    Metric.diam (closure U) ∈ exceptionalGapDiameters F := by
  classical
  by_contra hn
  let r := Metric.diam (closure U)
  let σ := gapDiameterFibre F r
  letI : Finite σ := gapDiameterFibre_finite F r (residualGap_diam_pos F i hi hU)
  let owner (s : σ) := s.val.1
  let C (s : σ) := closure s.val.2
  have hc (s : σ) : IsCompact (C s) := by
    obtain ⟨a,_,_,_,he⟩ := residualGap_actual_arc F s.val.1 s.property.2.1 s.property.1
    change IsCompact (closure s.val.2)
    rw [← he,closure_arcOpen]
    exact (Alpha.arc_upstream a).isArc.isCompact
  have hb (s : σ) : C s ⊆ frontier (D.pieces (owner s)) := by
    obtain ⟨a,ha,_,_,he⟩ := residualGap_actual_arc F s.val.1 s.property.2.1 s.property.1
    change closure s.val.2 ⊆ _
    rw [← he,closure_arcOpen]
    exact ha
  have hm (s : σ) (x : Plane) (hx : x ∈ C s) (c : Placement) :
      x ∉ I.marks c (owner s) := by
    intro h
    exact hn ⟨s.val.1,s.val.2,s.property.1,s.property.2.1,
      ⟨c,x,h,hx⟩,s.property.2.2⟩
  have hmatch (s : σ) (c : Placement) : ∃ t : σ, owner s ≠ owner t ∧
      ordinaryTransport D c (owner s) (owner t) '' C s = C t := by
    obtain ⟨j,V,hV,hne,hK,hwhole,hd⟩ := residualGap_nonexceptional_match J S s.val.1
      s.property.2.1 s.property.1 c (fun x hx => hm s x hx c)
    let t : σ := ⟨(j,V),hV,hK,hd.trans s.property.2.2⟩
    exact ⟨t,hne,hwhole⟩
  let s₀ : σ := ⟨(i,U),hU,hi,rfl⟩
  have hd := finite_whole_family_misses_residualClosure J S owner C hc hb hm hmatch s₀
  obtain ⟨a,_,has,_,he⟩ := residualGap_actual_arc F i hi hU
  have hx : a.start ∈ C s₀ := by
    change a.start ∈ closure U
    rw [← he,closure_arcOpen]
    exact arcEnd_mem a false
  exact Set.disjoint_left.mp hd hx has

/-- A Jordan circle punctured at a single point remains preconnected. -/
theorem jordan_puncture_preconnected {C : Set Plane} (hC : IsJordanCurve C)
    {p : Plane} (hp : p ∈ C) : IsPreconnected (C \ {p}) := by
  have hnot : ¬ C ⊆ ({p} : Set Plane) :=
    fun h => Alpha.curve_infinite hC ((Set.finite_singleton p).subset h)
  obtain ⟨q,hq,hqn⟩ := Set.not_subset.mp hnot
  have hpq : p ≠ q := fun h => hqn (Set.mem_singleton_iff.mpr h.symm)
  obtain ⟨A,B,hA,hB,hcov,_⟩ := (Alpha.jordanCurve_iff_upstream.mp hC).two_arcs hp hq hpq
  have hpart (X : Set Plane) (hX : Schoenflies.IsArcBetween X p q) :
      IsPreconnected (X \ {p}) := by
    apply hX.isPreconnected_diff.subset_closure
    · intro x hx
      exact ⟨hx.1,fun h => hx.2 (Or.inl (Set.mem_singleton_iff.mp h))⟩
    · intro x hx
      by_cases h : x = q
      · exact h.symm ▸ hX.right_mem_closure_diff
      · apply subset_closure
        exact ⟨hx.1,by
          intro hn
          rcases hn with he | he
          · exact hx.2 (Set.mem_singleton_iff.mpr he)
          · exact h (Set.mem_singleton_iff.mp he)⟩
  have he : (A \ {p}) ∪ (B \ {p}) = C \ {p} := by
    rw [← hcov]
    ext x
    simp only [mem_union,mem_sdiff]
    tauto
  rw [← he]
  exact IsPreconnected.union q ⟨hA.right_mem,hqn⟩ ⟨hB.right_mem,hqn⟩
    (hpart A hA) (hpart B hB)

theorem residualGaps_of_singleton {D : Three} {I : Incidence D} (F : Skeleton I)
    (i : Fin 3) {p : Plane} (hK : residualClosure F i = {p}) :
    (residualGaps F i).Finite := by
  have hp : p ∈ frontier (D.pieces i) := residualClosure_subset_frontier F i
    (hK.symm ▸ Set.mem_singleton p)
  have hpre := jordan_puncture_preconnected (Alpha.jordanPieceTopology _ (D.jordan i)).2.2.2.2 hp
  apply (Set.finite_singleton (frontier (D.pieces i) \ {p})).subset
  rintro U ⟨x,hx,rfl⟩
  rw [hK] at hx ⊢
  exact Set.mem_singleton_iff.mpr (hpre.connectedComponentIn hx)

/-- The full closure-gap provider. Exceptional diameters and finite
positive-diameter packing replace a return-word analysis. -/
theorem finiteClosureGaps {D : Three} {I : Incidence D}
    (J : IncidenceGeometry I) {F : Skeleton I}
    (S : SkeletonCertificate F) : FiniteClosureGaps F := by
  classical
  intro i hK
  by_cases hi : (residualClosure F i).Nontrivial
  · let W (r : ℝ) := {U : Set Plane | U ∈ residualGaps F i ∧ Metric.diam (closure U) = r}
    have hW (r : ℝ) (hr : r ∈ exceptionalGapDiameters F) : (W r).Finite := by
      obtain ⟨j,V,hV,hj,_,he⟩ := hr
      have hpos : 0 < r := he ▸ residualGap_diam_pos F j hj hV
      exact (residualGap_large_finite F i hi r hpos).subset (fun U h => ⟨h.1,h.2.ge⟩)
    apply ((exceptionalGapDiameters_finite F).biUnion hW).subset
    intro U hU
    exact mem_iUnion₂.mpr ⟨Metric.diam (closure U),gap_diameter_exceptional J S i hi hU,hU,rfl⟩
  · obtain ⟨p,hp⟩ := hK
    have he : residualClosure F i = {p} := by
      ext x
      constructor
      · intro hx
        apply Set.mem_singleton_iff.mpr
        by_contra hn
        exact hi ⟨x,hx,p,hp,hn⟩
      · intro hx
        exact (Set.mem_singleton_iff.mp hx).symm ▸ hp
    exact residualGaps_of_singleton F i he

end

end CurvedDudeney.Beta
