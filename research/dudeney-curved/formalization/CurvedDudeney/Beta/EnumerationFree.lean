import CurvedDudeney.ArcPacking
import CurvedDudeney.StraightClosure
import CurvedDudeney.Alpha.Extraction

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

end

end CurvedDudeney.Beta
