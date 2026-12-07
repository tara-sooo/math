import CurvedDudeney.Beta.RoundTwoFinite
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


/-- A subarc with both ends of its containing arc fills that arc.
This uses only the compact interval chart. -/
theorem arc_eq_of_contained_endpoints (a b : Arc)
    (hsub : a.carrier ⊆ b.carrier) (hs : b.start ∈ a.carrier)
    (ht : b.finish ∈ a.carrier) : a.carrier = b.carrier := by
  obtain ⟨l, r, _, he⟩ := arc_interval_of_containment b a hsub
  rw [he] at hs ht
  obtain ⟨s, hs, hse⟩ := hs
  obtain ⟨t, ht, hte⟩ := ht
  have hs0 : s = parameterZero := b.injective hse
  have ht1 : t = parameterOne := b.injective hte
  have hl : l = parameterZero := le_antisymm (hs0 ▸ hs.1) (parameterZero_le l)
  have hr : r = parameterOne := le_antisymm (parameter_le_one r) (ht1 ▸ ht.2)
  rw [he, hl, hr]
  apply Set.Subset.antisymm
  · rintro x ⟨u, _, rfl⟩
    exact ⟨u, rfl⟩
  · rintro x ⟨u, rfl⟩
    exact ⟨u, ⟨parameterZero_le u, parameter_le_one u⟩, rfl⟩

/-- The open part is dense in the entire actual compact arc. -/
theorem closure_arcOpen (a : Arc) : closure (arcOpen a) = a.carrier := by
  have hc := (Alpha.arc_upstream a).isArc.isClosed
  apply Subset.antisymm (closure_minimal (fun _ h => h.1) hc)
  intro x hx
  by_cases hs : x = a.start
  · exact hs.symm ▸ (Alpha.arc_upstream a).left_mem_closure_diff
  by_cases ht : x = a.finish
  · exact ht.symm ▸ (Alpha.arc_upstream a).right_mem_closure_diff
  exact subset_closure ⟨hx, by simpa only [mem_insert_iff, mem_singleton_iff, not_or] using And.intro hs ht⟩

/-- A connected subset avoiding the two cuts is on one side of a
two-arc cover. The open ambient complements need only be disjoint
relative to the subset. -/
theorem preconnected_avoids_two_cuts {C A B T : Set Plane} {p q : Plane}
    (hA : IsClosed A) (hB : IsClosed B) (hcover : A ∪ B = C)
    (hmeet : A ∩ B = {p, q}) (hT : IsPreconnected T)
    (hsub : T ⊆ C) (havoid : ∀ x ∈ T, x ∉ ({p, q} : Set Plane)) :
    T ⊆ A ∨ T ⊆ B := by
  have hdis (x : Plane) (hx : x ∈ T) : ¬ (x ∈ A ∧ x ∈ B) :=
    fun h => havoid x hx (hmeet ▸ h)
  by_cases h : T ⊆ A
  · exact Or.inl h
  · right
    by_contra hn
    obtain ⟨x, hx, hxA⟩ := Set.not_subset.mp h
    obtain ⟨y, hy, hyB⟩ := Set.not_subset.mp hn
    have hcov : T ⊆ Aᶜ ∪ Bᶜ := by
      intro z hz
      by_cases hzA : z ∈ A
      · exact Or.inr (fun hzB => hdis z hz ⟨hzA, hzB⟩)
      · exact Or.inl hzA
    obtain ⟨z, hz, hzA, hzB⟩ :=
      hT Aᶜ Bᶜ hA.isOpen_compl hB.isOpen_compl hcov ⟨x, hx, hxA⟩ ⟨y, hy, hyB⟩
    have h := hsub hz
    rw [← hcover] at h
    exact h.elim hzA hzB

/-- Any actual subarc of a Jordan circle is one of the two closed
arcs determined by its endpoints. Its open part is relatively open. -/
theorem arcOpen_relative_jordan {C : Set Plane} (hC : IsJordanCurve C)
    (a : Arc) (hsub : a.carrier ⊆ C) :
    ∃ U : Set Plane, IsOpen U ∧ arcOpen a = C ∩ U := by
  obtain ⟨A, B, hA, hB, hcov, hmeet⟩ :=
    (Alpha.jordanCurve_iff_upstream.mp hC).two_arcs
      (hsub (arcEnd_mem a false)) (hsub (arcEnd_mem a true))
      (Alpha.arc_start_ne_finish a)
  change A ∩ B = {a.start, a.finish} at hmeet
  have hs := preconnected_avoids_two_cuts hA.isArc.isClosed hB.isArc.isClosed
    hcov hmeet (Alpha.arc_upstream a).isPreconnected_diff
    (fun _ h => hsub h.1) (fun _ h => h.2)
  have cover (X : Set Plane) (hX : Schoenflies.IsArcBetween X a.start a.finish)
      (hh : arcOpen a ⊆ X) : a.carrier = X := by
    obtain ⟨b, hb, hbs, hbt⟩ := Alpha.arc_of_upstream hX
    have hcl := closure_minimal hh hX.isArc.isClosed
    rw [closure_arcOpen] at hcl
    have he := arc_eq_of_contained_endpoints a b (hb.symm ▸ hcl)
      (hbs.symm ▸ arcEnd_mem a false) (hbt.symm ▸ arcEnd_mem a true)
    exact he.trans hb
  rcases hs with hs | hs
  · have he := cover A hA hs
    refine ⟨Bᶜ, hB.isArc.isClosed.isOpen_compl, ?_⟩
    rw [arcOpen, he, ← hmeet, ← hcov]
    ext x
    simp only [mem_sdiff, mem_inter_iff, mem_union, mem_compl_iff]
    tauto
  · have he := cover B hB hs
    refine ⟨Aᶜ, hA.isArc.isClosed.isOpen_compl, ?_⟩
    rw [arcOpen, he, ← hmeet, ← hcov]
    ext x
    simp only [mem_sdiff, mem_inter_iff, mem_union, mem_compl_iff]
    tauto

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

/-- An increasing self-isometry on a compact ordered arc fixes every
point. A monotone nonstationary orbit would give a uniformly separated
sequence inside a compact interval chart. -/
theorem increasing_arc_isometry_fixed_independent (a : Arc)
    (f : Plane ≃ᵢ Plane) (g : ArcParameter → ArcParameter)
    (hg : StrictMono g) (ha : ∀ t, f (a.point t) = a.point (g t)) :
    ∀ x ∈ a.carrier, f x = x := by
  -- Nested prefixes are compact; a strict inclusion of congruent compact
  -- sets is ruled out by the separated-points lemma.
  have compact_no_strict (K : Set Plane) (hc : IsCompact K)
      (F : Plane ≃ᵢ Plane) (hsub : F '' K ⊆ K) : F '' K = K := by
    apply Subset.antisymm hsub
    intro x hx
    by_contra hn
    obtain ⟨δ, hδ, hb⟩ := Metric.isOpen_iff.mp
      (hc.image F.continuous).isClosed.isOpen_compl x hn
    let u : ℕ → Plane := Nat.rec x (fun _ y => F y)
    have hu (n : ℕ) : u n ∈ K := by
      induction n with
      | zero => exact hx
      | succ n ih => exact hsub ⟨u n, ih, rfl⟩
    have hsep : ∀ i j : ℕ, i < j → δ ≤ dist (u i) (u j) := by
      intro i
      induction i with
      | zero =>
        intro j hj
        cases j with
        | zero => omega
        | succ j =>
          by_contra! hlt
          exact (hb (show u (j+1) ∈ Metric.ball x δ by
            rw [Metric.mem_ball, dist_comm]; exact hlt)) ⟨u j, hu j, rfl⟩
      | succ i ih =>
        intro j hj
        cases j with
        | zero => omega
        | succ j =>
          change δ ≤ dist (F (u i)) (F (u j))
          rw [F.dist_eq]
          exact ih j (by omega)
    have hsep' (i j : ℕ) (hne : i ≠ j) : δ ≤ dist (u i) (u j) := by
      rcases lt_or_gt_of_ne hne with h | h
      · exact hsep i j h
      · rw [dist_comm]
        exact hsep j i h
    letI : Finite ℕ := finite_of_separated_points K hc u hu δ hδ hsep'
    exact not_finite ℕ
  intro x hx
  obtain ⟨t, rfl⟩ := hx
  rw [ha]
  congr 1
  by_contra hn
  -- Use the forward orbit when t increases; use a compact suffix when
  -- it decreases. Strict order of g makes the corresponding image proper.
  rcases lt_or_gt_of_ne (Ne.symm hn) with h | h
  · let K := a.point '' Set.Ici t
    have hc : IsCompact K := isClosed_Ici.isCompact.image a.continuous
    have hsub : f '' K ⊆ K := by
      rintro _ ⟨_, ⟨s, hs, rfl⟩, rfl⟩
      exact ⟨g s, h.le.trans (hg.monotone hs), (ha s).symm⟩
    have he := compact_no_strict K hc f hsub
    have hm : a.point t ∈ f '' K := he.symm ▸ (show a.point t ∈ K from ⟨t, Set.mem_Ici.mpr le_rfl, rfl⟩)
    obtain ⟨_, ⟨s, hs, rfl⟩, hf⟩ := hm
    have heq := a.injective ((ha s).symm.trans hf)
    have hle : g t ≤ g s := hg.monotone (show t ≤ s from hs)
    rw [heq] at hle
    exact (not_lt_of_ge hle) h
  · let K := a.point '' Set.Iic t
    have hc : IsCompact K := isClosed_Iic.isCompact.image a.continuous
    have hsub : f '' K ⊆ K := by
      rintro _ ⟨_, ⟨s, hs, rfl⟩, rfl⟩
      exact ⟨g s, (hg.monotone hs).trans h.le, (ha s).symm⟩
    have he := compact_no_strict K hc f hsub
    have hm : a.point t ∈ f '' K := he.symm ▸ (show a.point t ∈ K from ⟨t, Set.mem_Iic.mpr le_rfl, rfl⟩)
    obtain ⟨_, ⟨s, hs, rfl⟩, hf⟩ := hm
    have heq := a.injective ((ha s).symm.trans hf)
    have hle : g s ≤ g t := hg.monotone (show s ≤ t from hs)
    rw [heq] at hle
    exact (not_lt_of_ge hle) h

/-- Self-isometries of arbitrary compact arcs square to the identity on
the arc. This independent version does not import Gamma or RoundTwo. -/
theorem arc_self_isometry_square_independent (a : Arc) (f : Plane ≃ᵢ Plane)
    (hf : f '' a.carrier = a.carrier) :
    ∀ x ∈ a.carrier, f (f x) = x := by
  have hm : Set.range (fun t => f (a.point t)) ⊆ a.carrier := by
    rintro _ ⟨t, rfl⟩
    rw [← hf]
    exact ⟨a.point t, ⟨t, rfl⟩, rfl⟩
  let u := parameterMap a (fun t => f (a.point t)) hm
  have hu (t : ArcParameter) : a.point (u t) = f (a.point t) :=
    parameterMap_actual _ _ _ _
  have hui := parameterMap_injective a _ hm (f.injective.comp a.injective)
  have huc := parameterMap_continuous a _ hm (f.continuous.comp a.continuous)
  have hmono : StrictMono (fun t => u (u t)) := by
    rcases parameter_order u huc hui with h | h
    · exact fun _ _ hst => h (h hst)
    · exact fun _ _ hst => h (h hst)
  exact increasing_arc_isometry_fixed_independent a (f.trans f)
    (fun t => u (u t)) hmono (by
      intro t
      change f (f (a.point t)) = a.point (u (u t))
      rw [hu, hu])

/-- Endpoints and open parts are intrinsic to the carrier, not to the
orientation or parametrization of the chosen arc. -/
theorem arcOpen_eq_of_carrier_eq (a b : Arc) (h : a.carrier = b.carrier) :
    arcOpen a = arcOpen b := by
  let u := parameterMap b a.point h.le
  have hu (t : ArcParameter) : b.point (u t) = a.point t :=
    parameterMap_actual _ _ _ _
  have hs : Function.Surjective u := by
    intro t
    have ht : b.point t ∈ a.carrier := h.symm ▸ (show b.point t ∈ b.carrier from ⟨t, rfl⟩)
    obtain ⟨s, he⟩ := ht
    exact ⟨s, b.injective ((hu s).trans he)⟩
  have ho := parameter_order u (parameterMap_continuous b a.point h.le a.continuous)
    (parameterMap_injective b a.point h.le a.injective)
  rcases parameter_endpoints_of_surjective u hs ho with he | he
  · have h0 := hu parameterZero
    have h1 := hu parameterOne
    rw [he.1] at h0
    rw [he.2] at h1
    change b.start = a.start at h0
    change b.finish = a.finish at h1
    rw [arcOpen, arcOpen, h, h0, h1]
  · have h0 := hu parameterZero
    have h1 := hu parameterOne
    rw [he.1] at h0
    rw [he.2] at h1
    change b.finish = a.start at h0
    change b.start = a.finish at h1
    rw [arcOpen, arcOpen, h, ← h0, ← h1, Set.pair_comm]

/-- Coordinate intervals for arbitrary compact subarcs, including the
exact open part. -/
theorem arc_interval_open_of_containment (a b : Arc) (h : b.carrier ⊆ a.carrier) :
    ∃ l r : ArcParameter, l < r ∧ b.carrier = a.point '' Icc l r ∧
      arcOpen b = a.point '' Ioo l r := by
  obtain ⟨l, r, hlr, he⟩ := arc_interval_of_containment a b h
  have hc : b.carrier = (intervalSubarc a l r hlr).carrier := by
    rw [intervalSubarc_carrier, he]
  exact ⟨l, r, hlr, he, (arcOpen_eq_of_carrier_eq _ _ hc).trans
    (intervalSubarc_open a l r hlr)⟩

/-- Interior disjointness is exactly the interval-separation condition
needed by compact-chart packing. -/
theorem disjoint_arc_intervals {σ : Type*} (a : Arc) (A : σ → Arc)
    (lo hi : σ → ArcParameter) (hp : ∀ i, lo i < hi i)
    (hopen : ∀ i, arcOpen (A i) = a.point '' Ioo (lo i) (hi i))
    (hd : ∀ i j, i ≠ j → Disjoint (arcOpen (A i)) (arcOpen (A j))) :
    ∀ i j, i ≠ j → hi i ≤ lo j ∨ hi j ≤ lo i := by
  intro i j hne
  by_contra! hn
  let s := max (lo i) (lo j)
  let t := min (hi i) (hi j)
  have hst : s < t := lt_min
    (max_lt_iff.mpr ⟨hp i, hn.1⟩) (max_lt_iff.mpr ⟨hn.2, hp j⟩)
  have hst' : (s : ℝ) < (t : ℝ) := hst
  let u : ArcParameter := ⟨((s : ℝ) + (t : ℝ))/2,
    ⟨by linarith [s.property.1, t.property.1],
     by linarith [s.property.2, t.property.2]⟩⟩
  have hsu : s < u := by change (s : ℝ) < ((s : ℝ)+(t : ℝ))/2; linarith
  have hut : u < t := by change ((s : ℝ)+(t : ℝ))/2 < (t : ℝ); linarith
  have hui : a.point u ∈ arcOpen (A i) := by
    rw [hopen i]
    exact ⟨u, ⟨(le_max_left _ _).trans_lt hsu, hut.trans_le (min_le_left _ _)⟩, rfl⟩
  have huj : a.point u ∈ arcOpen (A j) := by
    rw [hopen j]
    exact ⟨u, ⟨(le_max_right _ _).trans_lt hsu, hut.trans_le (min_le_right _ _)⟩, rfl⟩
  exact Set.disjoint_left.mp (hd i j hne) hui huj

/-- In a single chart, arbitrary pairwise interior-disjoint arcs with a
positive lower bound on a witnessed diameter form a finite family. -/
theorem finite_large_arcs_in_chart {σ : Type*} (a : Arc) (A : σ → Arc)
    (hsub : ∀ i, (A i).carrier ⊆ a.carrier)
    (hd : ∀ i j, i ≠ j → Disjoint (arcOpen (A i)) (arcOpen (A j)))
    (δ : ℝ) (hδ : 0 < δ)
    (hsize : ∀ i, ∃ x ∈ (A i).carrier, ∃ y ∈ (A i).carrier, δ ≤ dist x y) :
    Finite σ := by
  classical
  choose lo hi hp hc hopen using fun i => arc_interval_open_of_containment a (A i) (hsub i)
  have hsep := disjoint_arc_intervals a A lo hi hp hopen hd
  have hall : Set.univ ⊆ {i | ∃ s t : ArcParameter,
      lo i ≤ s ∧ s ≤ hi i ∧ lo i ≤ t ∧ t ≤ hi i ∧ δ ≤ dist (a.point s) (a.point t)} := by
    intro i _
    obtain ⟨x, hx, y, hy, hxy⟩ := hsize i
    rw [hc i] at hx hy
    obtain ⟨s, hs, rfl⟩ := hx
    obtain ⟨t, ht, rfl⟩ := hy
    exact ⟨s, t, hs.1, hs.2, ht.1, ht.2, hxy⟩
  exact Set.finite_univ_iff.mp ((finite_large_interval_images a lo hi hsep δ hδ).subset hall)

/-- If every member of a disjoint family contains the same point, a
single chart suffices to prove finiteness (including arc endpoints). -/
theorem finite_arcs_at_point_in_chart {σ : Type*} (a : Arc) (A : σ → Arc)
    (hsub : ∀ i, (A i).carrier ⊆ a.carrier)
    (hd : ∀ i j, i ≠ j → Disjoint (arcOpen (A i)) (arcOpen (A j)))
    (x : Plane) (hx : ∀ i, x ∈ (A i).carrier) : Finite σ := by
  classical
  by_cases he : Nonempty σ
  · obtain ⟨i⟩ := he
    obtain ⟨t, ht⟩ := hsub i (hx i)
    choose lo hi hp hc hopen using fun i => arc_interval_open_of_containment a (A i) (hsub i)
    have hsep := disjoint_arc_intervals a A lo hi hp hopen hd
    have hfinite := finite_intervals_at_mark
      (fun i => (lo i : ℝ)) (fun i => (hi i : ℝ))
      (fun i => hp i) (fun i j hij => hsep i j hij) (t : ℝ)
    have hall : Set.univ ⊆ {i | (lo i : ℝ) ≤ (t : ℝ) ∧ (t : ℝ) ≤ (hi i : ℝ)} := by
      intro j _
      have hj := hx j
      rw [hc j] at hj
      obtain ⟨u, hu, heq⟩ := hj
      have hut := a.injective (heq.trans ht.symm)
      exact hut ▸ hu
    exact Set.finite_univ_iff.mp (hfinite.subset hall)
  · letI : IsEmpty σ := not_nonempty_iff.mp he
    infer_instance

/-- Globalization to an arbitrary Jordan curve. An arc not contained in
one of the two compact charts must contain one of the two chart cuts in
its open part. Each cut belongs to at most one disjoint open arc.
This argument works without a rectifiable parametrization. -/
theorem finite_arc_family_of_chart_finite {σ : Type*} {C : Set Plane}
    (hC : IsJordanCurve C) (A : σ → Arc)
    (hsub : ∀ i, (A i).carrier ⊆ C)
    (hd : ∀ i j, i ≠ j → Disjoint (arcOpen (A i)) (arcOpen (A j)))
    (hlocal : ∀ a : Arc, {i | (A i).carrier ⊆ a.carrier}.Finite) :
    Finite σ := by
  classical
  by_cases he : Nonempty σ
  · obtain ⟨i⟩ := he
    let p := (A i).start
    let q := (A i).finish
    obtain ⟨P, Q, hP, hQ, hcov, hmeet⟩ :=
      (Alpha.jordanCurve_iff_upstream.mp hC).two_arcs
        (hsub i (arcEnd_mem (A i) false)) (hsub i (arcEnd_mem (A i) true))
        (Alpha.arc_start_ne_finish (A i))
    obtain ⟨b, hb, _, _⟩ := Alpha.arc_of_upstream hP
    obtain ⟨d, hd', _, _⟩ := Alpha.arc_of_upstream hQ
    have hp : {j | p ∈ arcOpen (A j)}.Finite := by
      apply Set.Subsingleton.finite
      intro j hj k hk
      by_contra hn
      exact Set.disjoint_left.mp (hd j k hn) hj hk
    have hq : {j | q ∈ arcOpen (A j)}.Finite := by
      apply Set.Subsingleton.finite
      intro j hj k hk
      by_contra hn
      exact Set.disjoint_left.mp (hd j k hn) hj hk
    have hfin := ((hlocal b).union (hlocal d)).union (hp.union hq)
    apply Set.finite_univ_iff.mp
    apply hfin.subset
    intro j _
    by_cases hpj : p ∈ arcOpen (A j)
    · exact Or.inr (Or.inl hpj)
    by_cases hqj : q ∈ arcOpen (A j)
    · exact Or.inr (Or.inr hqj)
    have hav : ∀ x ∈ arcOpen (A j), x ∉ ({p,q} : Set Plane) := by
      intro x hx h
      simp only [mem_insert_iff, mem_singleton_iff] at h
      rcases h with h | h
      · exact hpj (h ▸ hx)
      · exact hqj (h ▸ hx)
    have hside := preconnected_avoids_two_cuts hP.isArc.isClosed hQ.isArc.isClosed
      hcov hmeet (Alpha.arc_upstream (A j)).isPreconnected_diff
      (fun _ h => hsub j h.1) hav
    left
    rcases hside with h | h
    · left
      change (A j).carrier ⊆ b.carrier
      rw [hb, ← closure_arcOpen]
      exact closure_minimal h hP.isArc.isClosed
    · right
      change (A j).carrier ⊆ d.carrier
      rw [hd', ← closure_arcOpen]
      exact closure_minimal h hQ.isArc.isClosed
  · letI : IsEmpty σ := not_nonempty_iff.mp he
    infer_instance

/-- Global diameter packing for disjoint open arcs of a Jordan curve,
with no assumption on the length, tangent, or measure of the curve. -/
theorem finite_large_arcs_in_jordan {σ : Type*} {C : Set Plane}
    (hC : IsJordanCurve C) (A : σ → Arc) (hsub : ∀ i, (A i).carrier ⊆ C)
    (hd : ∀ i j, i ≠ j → Disjoint (arcOpen (A i)) (arcOpen (A j)))
    (δ : ℝ) (hδ : 0 < δ)
    (hsize : ∀ i, ∃ x ∈ (A i).carrier, ∃ y ∈ (A i).carrier, δ ≤ dist x y) :
    Finite σ := by
  apply finite_arc_family_of_chart_finite hC A hsub hd
  intro a
  let W := {i | (A i).carrier ⊆ a.carrier}
  change Finite W
  exact finite_large_arcs_in_chart a (fun i : W => A i.val)
    (fun i => i.property) (fun i j h => hd i.val j.val (fun he => h (Subtype.ext he)))
    δ hδ (fun i => hsize i.val)

/-- Finitely many interior-disjoint compact arcs meet a marked point
on an arbitrary Jordan curve, even at their endpoints. -/
theorem finite_arcs_at_point_in_jordan {σ : Type*} {C : Set Plane}
    (hC : IsJordanCurve C) (A : σ → Arc) (hsub : ∀ i, (A i).carrier ⊆ C)
    (hd : ∀ i j, i ≠ j → Disjoint (arcOpen (A i)) (arcOpen (A j)))
    (x : Plane) (hx : ∀ i, x ∈ (A i).carrier) : Finite σ := by
  apply finite_arc_family_of_chart_finite hC A hsub hd
  intro a
  let W := {i | (A i).carrier ⊆ a.carrier}
  change Finite W
  exact finite_arcs_at_point_in_chart a (fun i : W => A i.val)
    (fun i => i.property) (fun i j h => hd i.val j.val (fun he => h (Subtype.ext he)))
    x (fun i => hx i.val)

/-- A closed subarc with both ends in K and its interior outside K is
exactly one connected component of the relative complement. -/
theorem arcOpen_is_component {C K : Set Plane} (hC : IsJordanCurve C)
    (a : Arc) (hsub : a.carrier ⊆ C) (hs : a.start ∈ K) (ht : a.finish ∈ K)
    (hmiss : Disjoint (arcOpen a) K) {x : Plane} (hx : x ∈ arcOpen a) :
    arcOpen a = connectedComponentIn (C \ K) x := by
  have hUsub : arcOpen a ⊆ C \ K := fun _ h =>
    ⟨hsub h.1, fun hk => Set.disjoint_left.mp hmiss h hk⟩
  have hleft := (Alpha.arc_upstream a).isPreconnected_diff.subset_connectedComponentIn hx hUsub
  apply Subset.antisymm hleft
  let T := connectedComponentIn (C \ K) x
  have hT : T ⊆ C \ K := connectedComponentIn_subset _ _
  obtain ⟨U, hU, he⟩ := arcOpen_relative_jordan hC a hsub
  have hcov : T ⊆ U ∪ a.carrierᶜ := by
    intro y hy
    by_cases hyA : y ∈ a.carrier
    · left
      have hyOpen : y ∈ arcOpen a := by
        refine ⟨hyA, ?_⟩
        intro h
        simp only [mem_insert_iff, mem_singleton_iff] at h
        rcases h with h | h
        · exact (hT hy).2 (h.symm ▸ hs)
        · exact (hT hy).2 (h.symm ▸ ht)
      rw [he] at hyOpen
      exact hyOpen.2
    · exact Or.inr hyA
  intro y hy
  by_contra hn
  have hyU : y ∉ U := by
    intro h
    apply hn
    change y ∈ arcOpen a
    rw [he]
    exact ⟨(hT hy).1, h⟩
  have hyA : y ∈ a.carrierᶜ := (hcov hy).resolve_left hyU
  have hxU : x ∈ U := (he ▸ hx).2
  obtain ⟨z, hz, hzU, hzA⟩ :=
    (isPreconnected_connectedComponentIn (F := C \ K) (x := x))
      U a.carrierᶜ hU (Alpha.arc_upstream a).isArc.isClosed.isOpen_compl hcov
      ⟨x, hleft hx, hxU⟩ ⟨y, hy, hyA⟩
  have hzOpen : z ∈ arcOpen a := by
    rw [he]
    exact ⟨(hT hz).1, hzU⟩
  exact hzA hzOpen.1

/-- The actual bounded complementary interval in one compact chart,
not a chosen fitted arc. Its endpoints are members of the closed K. -/
theorem gap_arc_in_chart {K : Set Plane} (hK : IsClosed K) (b : Arc)
    (hs : b.start ∈ K) (ht : b.finish ∈ K) {x : Plane}
    (hx : x ∈ b.carrier) (hxK : x ∉ K) :
    ∃ a : Arc, a.carrier ⊆ b.carrier ∧ a.start ∈ K ∧ a.finish ∈ K ∧
      x ∈ arcOpen a ∧ Disjoint (arcOpen a) K := by
  let L : Set ℝ := Subtype.val '' (b.point ⁻¹' K)
  have hLc : IsCompact L :=
    (hK.preimage b.continuous).isCompact.image continuous_subtype_val
  have hLsub : L ⊆ Icc (0 : ℝ) 1 := by
    rintro _ ⟨t, _, rfl⟩
    exact t.property
  have hcoord (t : ArcParameter) : (t : ℝ) ∈ L ↔ b.point t ∈ K := by
    constructor
    · rintro ⟨s, hs, he⟩
      have hst : s = t := Subtype.ext he
      exact hst ▸ hs
    · intro h
      exact ⟨t, h, rfl⟩
  have h0 : (0 : ℝ) ∈ L := ⟨parameterZero, hs, rfl⟩
  have h1 : (1 : ℝ) ∈ L := ⟨parameterOne, ht, rfl⟩
  obtain ⟨t, rfl⟩ := hx
  have htL : (t : ℝ) ∉ L := fun h => hxK ((hcoord t).mp h)
  have hlt : (0 : ℝ) < t := lt_of_le_of_ne t.property.1 (fun h => htL (h ▸ h0))
  have htr : (t : ℝ) < 1 := lt_of_le_of_ne t.property.2 (fun h => htL (h.symm ▸ h1))
  obtain ⟨g, hg⟩ := intervalGap_exists hLc h0 h1 hlt htr htL
  let l : ArcParameter := ⟨g.lo, hLsub g.lo_mem⟩
  let r : ArcParameter := ⟨g.hi, hLsub g.hi_mem⟩
  let a := intervalSubarc b l r g.proper
  refine ⟨a, ?_, ?_, ?_, ?_, ?_⟩
  · change (intervalSubarc b l r g.proper).carrier ⊆ b.carrier
    rw [intervalSubarc_carrier]
    rintro _ ⟨u, _, rfl⟩
    exact ⟨u, rfl⟩
  · change (intervalSubarc b l r g.proper).start ∈ K
    rw [intervalSubarc_start]
    exact (hcoord l).mp g.lo_mem
  · change (intervalSubarc b l r g.proper).finish ∈ K
    rw [intervalSubarc_finish]
    exact (hcoord r).mp g.hi_mem
  · change b.point t ∈ arcOpen (intervalSubarc b l r g.proper)
    rw [intervalSubarc_open]
    exact ⟨t, hg, rfl⟩
  · apply Set.disjoint_left.mpr
    intro y hy hyK
    change y ∈ arcOpen (intervalSubarc b l r g.proper) at hy
    rw [intervalSubarc_open] at hy
    obtain ⟨u, hu, rfl⟩ := hy
    exact g.empty_inside (u : ℝ) hu ((hcoord u).mpr hyK)

/-- Every gap of a closed subset with at least two points on an
arbitrary Jordan circle is the interior of an actual compact arc. -/
theorem jordan_gap_actual_arc {C K : Set Plane} (hC : IsJordanCurve C)
    (hK : IsClosed K) (hsub : K ⊆ C) {p q : Plane}
    (hp : p ∈ K) (hq : q ∈ K) (hpq : p ≠ q) {x : Plane} (hx : x ∈ C \ K) :
    ∃ a : Arc, a.carrier ⊆ C ∧ a.start ∈ K ∧ a.finish ∈ K ∧
      arcOpen a = connectedComponentIn (C \ K) x := by
  obtain ⟨A, B, hA, hB, hc, _⟩ :=
    (Alpha.jordanCurve_iff_upstream.mp hC).two_arcs (hsub hp) (hsub hq) hpq
  have hcover : x ∈ A ∪ B := hc.symm ▸ hx.1
  have make (P : Set Plane) (hP : Schoenflies.IsArcBetween P p q)
      (hPc : P ⊆ C) (hxP : x ∈ P) :
      ∃ a : Arc, a.carrier ⊆ C ∧ a.start ∈ K ∧ a.finish ∈ K ∧
        arcOpen a = connectedComponentIn (C \ K) x := by
    obtain ⟨b, hb, hbs, hbt⟩ := Alpha.arc_of_upstream hP
    obtain ⟨a, hab, has, hat, hxA, hmiss⟩ :=
      gap_arc_in_chart hK b (hbs.symm ▸ hp) (hbt.symm ▸ hq) (hb.symm ▸ hxP) hx.2
    have haC : a.carrier ⊆ C := hab.trans (hb.symm ▸ hPc)
    exact ⟨a, haC, has, hat, arcOpen_is_component hC a haC has hat hmiss hxA⟩
  rcases hcover with h | h
  · exact make A hA (fun _ h => hc ▸ Or.inl h) h
  · exact make B hB (fun _ h => hc ▸ Or.inr h) h

/-- The image of an arc under a prescribed global isometry, with the
actual parameter and endpoints. -/
def isometryArc (f : Plane ≃ᵢ Plane) (a : Arc) : Arc where
  point := f ∘ a.point
  continuous := f.continuous.comp a.continuous
  injective := f.injective.comp a.injective

theorem isometryArc_carrier (f : Plane ≃ᵢ Plane) (a : Arc) :
    (isometryArc f a).carrier = f '' a.carrier := by
  exact Set.range_comp f a.point

theorem isometryArc_open (f : Plane ≃ᵢ Plane) (a : Arc) :
    arcOpen (isometryArc f a) = f '' arcOpen a := by
  rw [arcOpen, isometryArc_carrier]
  change f '' a.carrier \ {f a.start, f a.finish} = f '' (a.carrier \ {a.start, a.finish})
  ext x
  constructor
  · rintro ⟨⟨y, hy, rfl⟩, hn⟩
    refine ⟨y, ⟨hy, ?_⟩, rfl⟩
    intro h
    apply hn
    simp only [mem_insert_iff, mem_singleton_iff] at h ⊢
    exact h.imp (congrArg f) (congrArg f)
  · rintro ⟨y, ⟨hy, hn⟩, rfl⟩
    refine ⟨⟨y, hy, rfl⟩, ?_⟩
    intro h
    apply hn
    simp only [mem_insert_iff, mem_singleton_iff] at h ⊢
    exact h.imp (fun he => f.injective he) (fun he => f.injective he)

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
