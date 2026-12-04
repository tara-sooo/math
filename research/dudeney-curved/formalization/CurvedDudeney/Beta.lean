import CurvedDudeney.Contracts

set_option autoImplicit false
noncomputable section
namespace CurvedDudeney.Beta
open Set
open scoped BigOperators

/-! R2 §§2–4. The shared types remain unchanged. The stronger certificates
below are explicit obligations, not assumptions on the original problem.
In particular an arbitrary shared Skeleton need not be a saturated one. -/

def SameArc {D : Three} (a b : IntrinsicArc D) : Prop :=
  a.owner = b.owner ∧ a.arc.carrier = b.arc.carrier

def MaximalStraight {D : Three} (a : IntrinsicArc D) : Prop :=
  a.arc.IsStraight ∧ ∀ b : IntrinsicArc D,
    b.owner = a.owner → b.arc.IsStraight →
    a.arc.carrier ⊆ b.arc.carrier → a.arc.carrier = b.arc.carrier

def arcPhysical {D : Three} (c : Placement) (a : IntrinsicArc D) : Set Plane :=
  match c with
  | .source => a.arc.carrier
  | .target => D.motion a.owner '' a.arc.carrier

def StraightOverlap {D : Three} (a b : IntrinsicArc D) : Prop :=
  MaximalStraight a ∧ MaximalStraight b ∧ a.owner ≠ b.owner ∧
    ∃ (c : Placement) (x y : Plane), x ≠ y ∧
      x ∈ arcPhysical c a ∧ x ∈ arcPhysical c b ∧
      y ∈ arcPhysical c a ∧ y ∈ arcPhysical c b

def MarkedArc {D : Three} (I : Incidence D) (a : IntrinsicArc D) : Prop :=
  ∃ (c : Placement) (x : Plane), x ∈ I.marks c a.owner ∧ x ∈ a.arc.carrier

def Marked {D : Three} (I : Incidence D) (p : IntrinsicPoint D) : Prop :=
  ∃ c, p.point ∈ I.marks c p.owner

def Selected {D : Three} {I : Incidence D} (F : Skeleton I)
    (p : IntrinsicPoint D) : Prop :=
  ∃ a ∈ F.selected, a.owner = p.owner ∧ p.point ∈ a.arc.carrier

def StraightGerm {D : Three} (p : IntrinsicPoint D) : Prop :=
  ∃ a : IntrinsicArc D, a.owner = p.owner ∧ a.arc.IsStraight ∧
    (p.point = a.arc.start ∨ p.point = a.arc.finish)

def ResidualContact {D : Three} {I : Incidence D} (F : Skeleton I)
    (p q : IntrinsicPoint D) : Prop :=
  ¬ Selected F p ∧ ¬ Selected F q ∧ p.owner ≠ q.owner ∧
    ∃ c, physical c p = physical c q

/-- Carrier equality, not equality of parametrizations, identifies a selected
maximal interval. Point contacts at marked sites are included in saturation. -/
structure SkeletonCertificate {D : Three} {I : Incidence D}
    (F : Skeleton I) : Prop where
  maximal : ∀ a ∈ F.selected, MaximalStraight a
  selectedExact : ∀ a : IntrinsicArc D, MaximalStraight a →
    ((∃ b ∈ F.selected, SameArc a b) ↔
      ∃ b : IntrinsicArc D, MaximalStraight b ∧ MarkedArc I b ∧
        Relation.ReflTransGen StraightOverlap b a)
  seedsExact : ∀ p : IntrinsicPoint D,
    p ∈ F.seed ↔ Marked I p ∧ ¬ Selected F p
  residualExact : ∀ p : IntrinsicPoint D,
    p ∈ F.residual ↔ ∃ q ∈ F.seed, Relation.ReflTransGen (ResidualContact F) q p
  ordinaryClosed : ∀ c p q, Ordinary I c p q → (Selected F p ↔ Selected F q)
  noStraight : ∀ p ∈ F.residual, ¬ StraightGerm p
  outerCovered : ∀ (c : Placement) (p : IntrinsicPoint D),
    physical c p ∈ frontier (match c with
      | .source => triangle
      | .target => square equalAreaSide) → Selected F p

def CertifiedBuildSkeleton : Prop :=
  ∀ (D : Three) (I : Incidence D), ∃ F : Skeleton I, SkeletonCertificate F

theorem buildSkeleton_of_certified (h : CertifiedBuildSkeleton) : BuildSkeleton := by
  intro D I
  obtain ⟨F, _⟩ := h D I
  exact ⟨F⟩

/-- Ordinary links in the used color are actual coincidences. An explicit
local uniqueness input is needed: Incidence.marks alone does not imply it. -/
def OrdinaryUnique {D : Three} (I : Incidence D) : Prop :=
  ∀ c p q r, Ordinary I c p q → Ordinary I c p r → q = r

theorem ordinary_symm {D : Three} {I : Incidence D} {c : Placement}
    {p q : IntrinsicPoint D} (h : Ordinary I c p q) : Ordinary I c q p :=
  ⟨h.1.symm, h.2.1.symm, h.2.2.2, h.2.2.1⟩

theorem other_other (c : Placement) : c.other.other = c := by
  cases c <;> rfl

theorem ordinary_inverse {D : Three} {I : Incidence D}
    (h : OrdinaryUnique I) {c : Placement} {p q r : IntrinsicPoint D}
    (hpq : Ordinary I c p q) (hqr : Ordinary I c q r) : r = p :=
  h c q r p hqr (ordinary_symm hpq)

/-- The actual rigid map in the selected placement; no separate fitted
or abstract isometry is introduced for ordinary correspondence. -/
def placementMotion (D : Three) (c : Placement) (i : Fin 3) : Plane ≃ᵢ Plane :=
  match c with
  | .source => IsometryEquiv.refl Plane
  | .target => D.motion i

theorem physical_eq_motion {D : Three} (c : Placement) (p : IntrinsicPoint D) :
    physical c p = placementMotion D c p.owner p.point := by
  cases c <;> rfl

def ordinaryTransport (D : Three) (c : Placement) (i j : Fin 3) : Plane ≃ᵢ Plane :=
  (placementMotion D c i).trans (placementMotion D c j).symm

theorem ordinaryTransport_actual (D : Three) (c : Placement) (i j : Fin 3) (x : Plane) :
    placementMotion D c j (ordinaryTransport D c i j x) = placementMotion D c i x := by
  simp [ordinaryTransport]

theorem ordinaryTransport_unique (D : Three) (c : Placement) (i j : Fin 3)
    (g : Plane ≃ᵢ Plane)
    (h : ∀ x, placementMotion D c j (g x) = placementMotion D c i x) :
    g = ordinaryTransport D c i j := by
  apply IsometryEquiv.ext
  intro x
  apply (placementMotion D c j).injective
  rw [h, ordinaryTransport_actual]

theorem ordinaryTransport_point {D : Three} {I : Incidence D} {c : Placement}
    {p q : IntrinsicPoint D} (h : Ordinary I c p q) :
    ordinaryTransport D c p.owner q.owner p.point = q.point := by
  apply (placementMotion D c q.owner).injective
  rw [ordinaryTransport_actual]
  simpa only [physical_eq_motion] using h.2.1

/- Deterministic path lemma. A stopped path is extended by a stationary
state, and an infinite range rules out all stationary or repeated states. -/
def walk {σ : Type*} (f : σ → σ) (s : σ) : ℕ → σ
  | 0 => s
  | n + 1 => f (walk f s n)

theorem walk_repeat {σ : Type*} (f : σ → σ) (s : σ) {i j : ℕ}
    (h : walk f s i = walk f s j) (k : ℕ) :
    walk f s (i + k) = walk f s (j + k) := by
  induction k with
  | zero => simpa using h
  | succ k ih =>
    change f (walk f s (i + k)) = f (walk f s (j + k))
    exact congrArg f ih

theorem finite_range_of_repeat {σ : Type*} (f : σ → σ) (s : σ)
    {i j : ℕ} (hlt : i < j) (h : walk f s i = walk f s j) :
    (Set.range (walk f s)).Finite := by
  apply (Set.finite_range (fun n : Fin j => walk f s n.val)).subset
  rintro x ⟨n, rfl⟩
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n < j
    · exact ⟨⟨n, hn⟩, rfl⟩
    · have he : j + (n - j) = n := by omega
      have hr := walk_repeat f s h (n - j)
      rw [he] at hr
      rw [← hr]
      exact ih (i + (n - j)) (by omega)

theorem injective_walk_of_infinite {σ : Type*} (f : σ → σ) (s : σ)
    (h : ¬ (Set.range (walk f s)).Finite) : Function.Injective (walk f s) := by
  intro i j hij
  rcases lt_trichotomy i j with hlt | he | hgt
  · exact (h (finite_range_of_repeat f s hlt hij)).elim
  · exact he
  · exact (h (finite_range_of_repeat f s hgt hij.symm)).elim

theorem finite_seed_union {σ τ : Type*} (seeds : Finset σ) (f : σ → ℕ → τ)
    (h : ∀ s ∈ seeds, (Set.range (f s)).Finite) :
    {x | ∃ s ∈ seeds, x ∈ Set.range (f s)}.Finite := by
  classical
  induction seeds using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    have hA := h a (Finset.mem_insert_self a t)
    have hT := ih (fun s hs => h s (Finset.mem_insert_of_mem hs))
    apply (hA.union hT).subset
    intro x hx
    obtain ⟨s, hs, hx⟩ := hx
    rcases Finset.mem_insert.mp hs with rfl | hs
    · exact Or.inl hx
    · exact Or.inr ⟨s, hs, hx⟩

/-- A finite-diameter-fiber argument shared by selected straight segments
and complementary gaps. The geometric compactness proof of finite fibers
and the ordinary holonomy proof of eventual exception are separate. -/
theorem finite_or_hits_exception {σ A : Type*} (f : σ → σ) (size : σ → A)
    (exceptional : Set σ) (s : σ)
    (hfiber : ∀ a, {x | size x = a}.Finite)
    (hpres : ∀ x, x ∉ exceptional → size (f x) = size x) :
    (Set.range (walk f s)).Finite ∨ ∃ n, walk f s n ∈ exceptional := by
  by_cases h : ∃ n, walk f s n ∈ exceptional
  · exact Or.inr h
  · left
    have hm (n : ℕ) : size (walk f s n) = size s := by
      induction n with
      | zero => rfl
      | succ n ih =>
        exact (hpres _ (fun hn => h ⟨n, hn⟩)).trans ih
    apply (hfiber (size s)).subset
    rintro x ⟨n, rfl⟩
    exact hm n

theorem walk_shift {σ : Type*} (f : σ → σ) (s : σ) (n : ℕ) :
    walk f (f s) n = walk f s (n+1) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    exact congrArg f ih

theorem exceptional_value_of_hit {σ A : Type*} (f : σ → σ) (size : σ → A)
    (exceptional : Set σ) (hpres : ∀ x, x ∉ exceptional → size (f x) = size x)
    (s : σ) (n : ℕ) (h : walk f s n ∈ exceptional) :
    ∃ t ∈ exceptional, size t = size s := by
  induction n generalizing s with
  | zero => exact ⟨s, h, rfl⟩
  | succ n ih =>
    by_cases hs : s ∈ exceptional
    · exact ⟨s, hs, rfl⟩
    · have hn : walk f (f s) n ∈ exceptional := by
        rw [walk_shift]
        exact h
      obtain ⟨t, ht, he⟩ := ih (f s) hn
      exact ⟨t, ht, he.trans (hpres s hs)⟩

theorem finite_exceptional_values {σ A : Type*} (f : σ → σ) (size : σ → A)
    (exceptional : Set σ) (hfin : exceptional.Finite)
    (hpres : ∀ x, x ∉ exceptional → size (f x) = size x)
    (hreach : ∀ s, ∃ n, walk f s n ∈ exceptional) :
    (Set.range size).Finite := by
  apply (hfin.image size).subset
  rintro a ⟨s, rfl⟩
  obtain ⟨n, hn⟩ := hreach s
  obtain ⟨t, ht, he⟩ := exceptional_value_of_hit f size exceptional hpres s n hn
  exact ⟨t, ht, he⟩

/-- The combinatorial part of finiteness of selected straight components:
once a path leaves the finite marked/neighbor set its size is constant.
The type of intervals must identify equal carriers, and the finite-fiber
hypothesis is the geometric uniform-continuity estimate. -/
theorem finite_reachable_by_size {σ A : Type*} (adj : σ → σ → Prop)
    (marked near : Set σ) (size : σ → A)
    (hm : marked.Finite) (hn : near.Finite)
    (hnear : ∀ x ∈ marked, ∀ y, adj x y → y ∈ near)
    (hpres : ∀ x y, adj x y → x ∉ marked → y ∉ marked → size x = size y)
    (hfiber : ∀ a, {x | size x = a}.Finite) :
    {x | ∃ y ∈ marked, Relation.ReflTransGen adj y x}.Finite := by
  let sizes := size '' (marked ∪ near)
  have hsizes : sizes.Finite := (hm.union hn).image size
  have hu : (⋃ a ∈ sizes, {x | size x = a}).Finite :=
    hsizes.biUnion (fun a _ => hfiber a)
  apply hu.subset
  intro x hx
  obtain ⟨y, hy, ht⟩ := hx
  have hsize : size x ∈ sizes := by
    induction ht with
    | refl => exact ⟨y, Or.inl hy, rfl⟩
    | @tail z w _ hzw ih =>
      by_cases hw : w ∈ marked
      · exact ⟨w, Or.inl hw, rfl⟩
      · by_cases hz : z ∈ marked
        · exact ⟨w, Or.inr (hnear z hz w hzw), rfl⟩
        · rw [← hpres z w hzw hz hw]
          exact ih
  exact Set.mem_iUnion₂.mpr ⟨size x, hsize, rfl⟩

theorem finite_of_finite_size_fibers {σ A : Type*} (size : σ → A)
    (hs : (Set.range size).Finite) (hfiber : ∀ a, {x | size x = a}.Finite) :
    (Set.univ : Set σ).Finite := by
  have hu : (⋃ a ∈ Set.range size, {x | size x = a}).Finite :=
    hs.biUnion (fun a _ => hfiber a)
  apply hu.subset
  intro x _
  exact Set.mem_iUnion₂.mpr ⟨size x, ⟨x, rfl⟩, rfl⟩

theorem finite_gap_family {σ A : Type*} (f : σ → σ) (size : σ → A)
    (exceptional : Set σ) (hfin : exceptional.Finite)
    (hfiber : ∀ a, {x | size x = a}.Finite)
    (hpres : ∀ x, x ∉ exceptional → size (f x) = size x)
    (hreach : ∀ s, ∃ n, walk f s n ∈ exceptional) :
    (Set.univ : Set σ).Finite :=
  finite_of_finite_size_fibers size
    (finite_exceptional_values f size exceptional hfin hpres hreach) hfiber

/-- Finite initial ordinary states obtained by deleting the marked seeds.
The stopped deterministic walks must cover the entire actual residual,
together with the original seeds. This equality is a geometric/path
decomposition obligation, not an arbitrary infinite subset of the boundary. -/
structure OrbitSaturation {D : Three} {I : Incidence D} (F : Skeleton I) where
  initial : Finset (State D)
  advance : State D → State D
  initialFromSeed : ∀ s ∈ initial, ∃ p ∈ F.seed,
    ResidualContact F p s.atPoint ∧
      physical s.next.other p = physical s.next.other s.atPoint
  step : ∀ s, advance s ≠ s → Ordinary I s.next s.atPoint (advance s).atPoint
  flip : ∀ s, advance s ≠ s → (advance s).next = s.next.other
  residualEq : F.residual = (↑F.seed : Set (IntrinsicPoint D)) ∪
    {p | ∃ s ∈ initial, p ∈ Set.range (fun n => (walk advance s n).atPoint)}

theorem infiniteRay_of_orbits {D : Three} {I : Incidence D} {F : Skeleton I}
    (E : OrbitSaturation F) (hinf : ¬ FiniteResidual F) :
    Nonempty (SimpleRay F) := by
  classical
  have hex : ∃ s ∈ E.initial, ¬ (Set.range (walk E.advance s)).Finite := by
    by_contra hn
    have hall : ∀ s ∈ E.initial, (Set.range (walk E.advance s)).Finite := by
      intro s hs
      by_contra hh
      exact hn ⟨s, hs, hh⟩
    have hpoints : ∀ s ∈ E.initial,
        (Set.range (fun n => (walk E.advance s n).atPoint)).Finite := by
      intro s hs
      apply ((hall s hs).image (fun z : State D => z.atPoint)).subset
      rintro p ⟨n, rfl⟩
      exact ⟨walk E.advance s n, ⟨n, rfl⟩, rfl⟩
    have hf := finite_seed_union E.initial
      (fun s n => (walk E.advance s n).atPoint) hpoints
    apply hinf
    unfold FiniteResidual
    rw [E.residualEq]
    exact F.seed.finite_toSet.union hf
  obtain ⟨s, hs, hi⟩ := hex
  have inj := injective_walk_of_infinite E.advance s hi
  have hmove (n : ℕ) : E.advance (walk E.advance s n) ≠ walk E.advance s n := by
    intro he
    exact Nat.succ_ne_self n (inj he)
  refine ⟨⟨walk E.advance s, inj, ?_, ?_, ?_⟩⟩
  · intro n
    exact E.step _ (hmove n)
  · intro n
    exact E.flip _ (hmove n)
  · intro n
    rw [E.residualEq]
    exact Or.inr ⟨s, hs, ⟨n, rfl⟩⟩

theorem ray_noStraight {D : Three} {I : Incidence D} {F : Skeleton I}
    (C : SkeletonCertificate F) (R : SimpleRay F) (n : ℕ) :
    ¬ StraightGerm (R.visit n).atPoint :=
  C.noStraight _ (R.inResidual n)

/-! Construct the finite list of starting states and the stopped walks
from actual point contacts. Only local uniqueness at an unmarked
occurrence is imported from Alpha. In particular the global residual
decomposition is proved rather than assumed. -/

def ColorContact {D : Three} {I : Incidence D} (F : Skeleton I)
    (c : Placement) (p q : IntrinsicPoint D) : Prop :=
  ¬ Selected F p ∧ ¬ Selected F q ∧ p.owner ≠ q.owner ∧ physical c p = physical c q

theorem colorContact_symm {D : Three} {I : Incidence D} {F : Skeleton I}
    {c : Placement} {p q : IntrinsicPoint D} (h : ColorContact F c p q) :
    ColorContact F c q p :=
  ⟨h.2.1, h.1, h.2.2.1.symm, h.2.2.2.symm⟩

theorem colorContact_residual {D : Three} {I : Incidence D} {F : Skeleton I}
    {c : Placement} {p q : IntrinsicPoint D} (h : ColorContact F c p q) :
    ResidualContact F p q :=
  ⟨h.1, h.2.1, h.2.2.1, c, h.2.2.2⟩

/-- Alpha supplies at most one other owner at an unmarked internal contact.
This includes a destination marked only in the other color. -/
def LocalContactUnique {D : Three} (I : Incidence D) : Prop :=
  ∀ (c : Placement) (p q r : IntrinsicPoint D),
    p.point ∉ I.marks c p.owner →
    p.owner ≠ q.owner → p.owner ≠ r.owner →
    physical c p = physical c q → physical c p = physical c r → q = r

theorem unmarked_of_outside_seed {D : Three} {I : Incidence D} {F : Skeleton I}
    (C : SkeletonCertificate F) {p : IntrinsicPoint D}
    (hn : p ∉ F.seed) (ho : ¬ Selected F p) : ¬ Marked I p := by
  intro hm
  exact hn ((C.seedsExact p).2 ⟨hm, ho⟩)

theorem contact_unique {D : Three} {I : Incidence D} {F : Skeleton I}
    (C : SkeletonCertificate F) (U : LocalContactUnique I)
    {c : Placement} {p q r : IntrinsicPoint D} (hn : p ∉ F.seed)
    (hq : ColorContact F c p q) (hr : ColorContact F c p r) : q = r :=
  U c p q r (fun hm => unmarked_of_outside_seed C hn hq.1 ⟨c, hm⟩)
    hq.2.2.1 hr.2.2.1 hq.2.2.2 hr.2.2.2

theorem contact_ordinary {D : Three} {I : Incidence D} {F : Skeleton I}
    (C : SkeletonCertificate F) {c : Placement} {p q : IntrinsicPoint D}
    (hp : p ∉ F.seed) (hq : q ∉ F.seed) (h : ColorContact F c p q) :
    Ordinary I c p q :=
  ⟨h.2.2.1, h.2.2.2,
    fun hm => unmarked_of_outside_seed C hp h.1 ⟨c, hm⟩,
    fun hm => unmarked_of_outside_seed C hq h.2.1 ⟨c, hm⟩⟩

theorem intrinsic_eq {D : Three} {p q : IntrinsicPoint D}
    (ho : p.owner = q.owner) (hp : p.point = q.point) : p = q := by
  cases p
  cases q
  simp_all

theorem state_eq {D : Three} {s t : State D}
    (hp : s.atPoint = t.atPoint) (hc : s.next = t.next) : s = t := by
  cases s
  cases t
  simp_all

theorem physical_owner_injective {D : Three} (c : Placement)
    {p q : IntrinsicPoint D} (ho : p.owner = q.owner)
    (hp : physical c p = physical c q) : p = q := by
  apply intrinsic_eq ho
  cases c with
  | source => exact hp
  | target =>
    have he : D.motion p.owner p.point = D.motion p.owner q.point := by
      simpa [physical, ← ho] using hp
    exact (D.motion p.owner).injective he

def phaseBit (c : Placement) : Bool :=
  match c with
  | .source => false
  | .target => true

theorem phaseBit_injective : Function.Injective phaseBit := by
  intro c d h
  cases c <;> cases d <;> simp_all [phaseBit]

theorem eq_other_of_ne (c d : Placement) (h : c ≠ d) : c = d.other := by
  cases c <;> cases d <;> simp_all [Placement.other]

def InitialState {D : Three} {I : Incidence D} (F : Skeleton I)
    (s : State D) : Prop :=
  s.atPoint ∉ F.seed ∧ ∃ p ∈ F.seed, ColorContact F s.next.other p s.atPoint

/-- A seed, a color and a destination owner determine at most one state.
No assumption about the number of unmarked contact points is needed. -/
theorem finite_initialStates {D : Three} {I : Incidence D} (F : Skeleton I) :
    {s : State D | InitialState F s}.Finite := by
  classical
  let key : {s : State D // InitialState F s} →
      (↥F.seed × Bool × Fin 3) := fun s =>
    (⟨Classical.choose s.property.2, (Classical.choose_spec s.property.2).1⟩,
      phaseBit s.val.next, s.val.atPoint.owner)
  have hk : Function.Injective key := by
    intro s t h
    have hp : Classical.choose s.property.2 = Classical.choose t.property.2 :=
      congrArg (fun k => k.1.val) h
    have hc : s.val.next = t.val.next :=
      phaseBit_injective (congrArg (fun k => k.2.1) h)
    have ho : s.val.atPoint.owner = t.val.atPoint.owner :=
      congrArg (fun k => k.2.2) h
    have hs := (Classical.choose_spec s.property.2).2
    have ht := (Classical.choose_spec t.property.2).2
    have hphys : physical s.val.next.other s.val.atPoint =
        physical s.val.next.other t.val.atPoint := calc
      _ = physical s.val.next.other (Classical.choose s.property.2) := hs.2.2.2.symm
      _ = physical s.val.next.other (Classical.choose t.property.2) :=
        congrArg (physical s.val.next.other) hp
      _ = _ := by rw [hc]; exact ht.2.2.2
    apply Subtype.ext
    exact state_eq (physical_owner_injective _ ho hphys) hc
  change Finite {s : State D // InitialState F s}
  exact Finite.of_injective key hk

def initialStates {D : Three} {I : Incidence D} (F : Skeleton I) :
    Finset (State D) :=
  (finite_initialStates F).toFinset

theorem mem_initialStates {D : Three} {I : Incidence D} {F : Skeleton I}
    {s : State D} : s ∈ initialStates F ↔ InitialState F s := by
  classical
  simp [initialStates]

def Eligible {D : Three} {I : Incidence D} (F : Skeleton I)
    (s : State D) (q : IntrinsicPoint D) : Prop :=
  s.atPoint ∉ F.seed ∧ q ∉ F.seed ∧ ColorContact F s.next s.atPoint q

def localAdvance {D : Three} {I : Incidence D} (F : Skeleton I)
    (s : State D) : State D := by
  classical
  exact if h : ∃ q, Eligible F s q then ⟨Classical.choose h, s.next.other⟩ else s

theorem advance_moved {D : Three} {I : Incidence D} (F : Skeleton I)
    (s : State D) (hne : localAdvance F s ≠ s) :
    Eligible F s (localAdvance F s).atPoint ∧
      (localAdvance F s).next = s.next.other := by
  classical
  by_cases h : ∃ q, Eligible F s q
  · have ha : localAdvance F s = ⟨Classical.choose h, s.next.other⟩ := by
      simp [localAdvance, h]
    rw [ha]
    exact ⟨Classical.choose_spec h, rfl⟩
  · have ha : localAdvance F s = s := by simp [localAdvance, h]
    exact (hne ha).elim

theorem advance_complete {D : Three} {I : Incidence D} {F : Skeleton I}
    (C : SkeletonCertificate F) (U : LocalContactUnique I)
    (s : State D) (q : IntrinsicPoint D) (h : Eligible F s q) :
    localAdvance F s = ⟨q, s.next.other⟩ := by
  classical
  have hex : ∃ r, Eligible F s r := ⟨q, h⟩
  have hr := Classical.choose_spec hex
  have he : Classical.choose hex = q :=
    contact_unique C U h.1 hr.2.2 h.2.2
  simp [localAdvance, hex, he]

def localCover {D : Three} {I : Incidence D} (F : Skeleton I) :
    Set (IntrinsicPoint D) :=
  (↑F.seed : Set (IntrinsicPoint D)) ∪
    {p | ∃ s ∈ initialStates F, p ∈ Set.range (fun n => (walk (localAdvance F) s n).atPoint)}

theorem walk_nonseed {D : Three} {I : Incidence D} {F : Skeleton I}
    (s : State D) (hs : s ∈ initialStates F) (n : ℕ) :
    (walk (localAdvance F) s n).atPoint ∉ F.seed := by
  induction n with
  | zero => exact (mem_initialStates.mp hs).1
  | succ n ih =>
    change (localAdvance F (walk (localAdvance F) s n)).atPoint ∉ F.seed
    by_cases he : localAdvance F (walk (localAdvance F) s n) = walk (localAdvance F) s n
    · rw [he]
      exact ih
    · exact (advance_moved F _ he).1.2.1

theorem walk_inResidual {D : Three} {I : Incidence D} {F : Skeleton I}
    (C : SkeletonCertificate F) (s : State D) (hs : s ∈ initialStates F) (n : ℕ) :
    (walk (localAdvance F) s n).atPoint ∈ F.residual := by
  induction n with
  | zero =>
    obtain ⟨p, hp, hc⟩ := (mem_initialStates.mp hs).2
    apply (C.residualExact _).2
    exact ⟨p, hp, Relation.ReflTransGen.single (colorContact_residual hc)⟩
  | succ n ih =>
    change (localAdvance F (walk (localAdvance F) s n)).atPoint ∈ F.residual
    by_cases he : localAdvance F (walk (localAdvance F) s n) = walk (localAdvance F) s n
    · rw [he]
      exact ih
    · obtain ⟨p, hp, ht⟩ := (C.residualExact _).1 ih
      exact (C.residualExact _).2
        ⟨p, hp, ht.tail (colorContact_residual (advance_moved F _ he).1.2.2)⟩

/-- At the first state the reverse contact returns to a seed. At later
states it returns to the previous visit (or the walk has stopped). -/
theorem backward_contact_covered {D : Three} {I : Incidence D} {F : Skeleton I}
    (C : SkeletonCertificate F) (U : LocalContactUnique I)
    (s : State D) (hs : s ∈ initialStates F) (n : ℕ) (q : IntrinsicPoint D)
    (h : ColorContact F (walk (localAdvance F) s n).next.other
      (walk (localAdvance F) s n).atPoint q) : q ∈ localCover F := by
  induction n with
  | zero =>
    obtain ⟨p, hp, hc⟩ := (mem_initialStates.mp hs).2
    have he : q = p := contact_unique C U (mem_initialStates.mp hs).1 h (colorContact_symm hc)
    rw [he]
    exact Or.inl hp
  | succ n ih =>
    change ColorContact F (localAdvance F (walk (localAdvance F) s n)).next.other
      (localAdvance F (walk (localAdvance F) s n)).atPoint q at h
    by_cases he : localAdvance F (walk (localAdvance F) s n) = walk (localAdvance F) s n
    · rw [he] at h
      exact ih h
    · have hm := advance_moved F _ he
      rw [hm.2, other_other] at h
      have hq : q = (walk (localAdvance F) s n).atPoint :=
        contact_unique C U hm.1.2.1 h (colorContact_symm hm.1.2.2)
      exact Or.inr ⟨s, hs, ⟨n, hq.symm⟩⟩

theorem localCover_closed {D : Three} {I : Incidence D} {F : Skeleton I}
    (C : SkeletonCertificate F) (U : LocalContactUnique I)
    {p q : IntrinsicPoint D} (hp : p ∈ localCover F)
    (h : ResidualContact F p q) : q ∈ localCover F := by
  obtain ⟨hnp, hnq, ho, c, hphy⟩ := h
  have hc : ColorContact F c p q := ⟨hnp, hnq, ho, hphy⟩
  by_cases hq : q ∈ F.seed
  · exact Or.inl hq
  rcases hp with hp | ⟨s, hs, ⟨n, rfl⟩⟩
  · let z : State D := ⟨q, c.other⟩
    have hz : z ∈ initialStates F := by
      apply mem_initialStates.mpr
      refine ⟨hq, p, hp, ?_⟩
      change ColorContact F c.other.other p q
      rw [other_other]
      exact hc
    exact Or.inr ⟨z, hz, ⟨0, rfl⟩⟩
  · by_cases hcn : c = (walk (localAdvance F) s n).next
    · rw [hcn] at hc
      have ha := advance_complete C U (walk (localAdvance F) s n) q
        ⟨walk_nonseed s hs n, hq, hc⟩
      refine Or.inr ⟨s, hs, ⟨n+1, ?_⟩⟩
      change (localAdvance F (walk (localAdvance F) s n)).atPoint = q
      rw [ha]
    · have hco := eq_other_of_ne _ _ hcn
      rw [hco] at hc
      exact backward_contact_covered C U s hs n q hc

theorem localCover_eq {D : Three} {I : Incidence D} {F : Skeleton I}
    (C : SkeletonCertificate F) (U : LocalContactUnique I) :
    F.residual = localCover F := by
  ext p
  constructor
  · intro hp
    obtain ⟨q, hq, ht⟩ := (C.residualExact p).1 hp
    clear hp
    induction ht with
    | refl => exact Or.inl hq
    | tail _ he ih => exact localCover_closed C U ih he
  · rintro (hp | ⟨s, hs, ⟨n, rfl⟩⟩)
    · exact F.seedIncluded hp
    · exact walk_inResidual C s hs n

def orbitSaturation_of_local {D : Three} {I : Incidence D} {F : Skeleton I}
    (C : SkeletonCertificate F) (U : LocalContactUnique I) : OrbitSaturation F where
  initial := initialStates F
  advance := localAdvance F
  initialFromSeed := by
    intro s hs
    obtain ⟨p, hp, h⟩ := (mem_initialStates.mp hs).2
    exact ⟨p, hp, colorContact_residual h, h.2.2.2⟩
  step := by
    intro s hs
    have h := (advance_moved F s hs).1
    exact contact_ordinary C h.1 h.2.1 h.2.2
  flip := fun s hs => (advance_moved F s hs).2
  residualEq := localCover_eq C U

theorem infiniteRay_of_local {D : Three} {I : Incidence D} {F : Skeleton I}
    (C : SkeletonCertificate F) (U : LocalContactUnique I)
    (h : ¬ FiniteResidual F) : Nonempty (SimpleRay F) :=
  infiniteRay_of_orbits (orbitSaturation_of_local C U) h

/- Material attachments retain actual intrinsic owners, endpoint maps and
interior matching. These elementary consequences require no abstract
realizability hypothesis. -/
def arcOpen (a : Arc) : Set Plane :=
  a.carrier \ {a.start, a.finish}

def arcEnd (a : Arc) (b : Bool) : Plane :=
  if b then a.finish else a.start

def attachmentPoint {D : Three} (G : MaterialGraph D) (e : Fin G.edgeCount)
    (b : Bool) (x : Plane) (hx : x ∈ (G.attachment e b).carrier) :
    IntrinsicPoint D :=
  ⟨(G.arc (G.endpoint e b)).owner, x,
    (G.arc (G.endpoint e b)).boundary (G.attachmentContained e b hx)⟩

theorem transport_mem {D : Three} (G : MaterialGraph D) (e : Fin G.edgeCount)
    {x : Plane} (hx : x ∈ (G.attachment e false).carrier) :
    G.transport e x ∈ (G.attachment e true).carrier := by
  rw [← G.wholeMatch e]
  exact ⟨x, hx, rfl⟩

theorem attachment_physical {D : Three} (G : MaterialGraph D) (e : Fin G.edgeCount)
    (x : Plane) (hx : x ∈ (G.attachment e false).carrier) :
    physical (G.color e) (attachmentPoint G e false x hx) =
      physical (G.color e)
        (attachmentPoint G e true (G.transport e x) (transport_mem G e hx)) := by
  have ht := G.actualTransport e x
  cases hc : G.color e with
  | source =>
    simp only [hc] at ht
    simpa [physical, attachmentPoint, hc] using ht.symm
  | target =>
    simp only [hc] at ht
    simp [physical, attachmentPoint, ht]

theorem attachment_ordinary {D : Three} {I : Incidence D}
    (G : MaterialGraph D) (e : Fin G.edgeCount) (x : Plane)
    (hx : x ∈ (G.attachment e false).carrier)
    (h0 : x ∉ I.marks (G.color e) (G.arc (G.endpoint e false)).owner)
    (h1 : G.transport e x ∉ I.marks (G.color e) (G.arc (G.endpoint e true)).owner) :
    Ordinary I (G.color e) (attachmentPoint G e false x hx)
      (attachmentPoint G e true (G.transport e x) (transport_mem G e hx)) :=
  ⟨G.distinctOwners e, attachment_physical G e x hx, h0, h1⟩

/-- The unsigned counting part of R2 §4, with the two-port identity,
injection into marked incidences and exclusion of four internal gaps. -/
theorem rank_count (v e gaps ports paired marked : ℕ)
    (hpos : 0 < gaps) (hdegree : gaps + 2 * v = 2 * e)
    (hports : 2 * ports = 2 * paired + marked + gaps)
    (hinj : gaps ≤ marked) (hbound : marked ≤ 4) (hnotfour : gaps ≠ 4) :
    gaps = 2 ∧ e = v + 1 ∧ marked % 2 = 0 := by
  omega

/-- Signed band-side cancellation works in any additive commutative group,
in particular angles modulo a full turn. The premise says that the actual
two endpoint contributions of each band are opposite. -/
theorem signed_endpoint_cancel {A : Type*} [AddCommGroup A] {E : Type*}
    (edges : Finset E) (contrib : E → Bool → A)
    (h : ∀ e ∈ edges, contrib e true = -contrib e false) :
    (∑ e ∈ edges, (contrib e false + contrib e true)) = 0 := by
  apply Finset.sum_eq_zero
  intro e he
  rw [h e he]
  exact add_neg_cancel _

/-- Sign action on an additive angle group (true means minus). -/
def signAct {A : Type*} [AddCommGroup A] (neg : Bool) (x : A) : A :=
  if neg then -x else x

def signFlip (a b : Bool) : Bool :=
  if b then !a else a

/-- Expansion of one signed rotation step. The angle of a product
R(theta) J^rev * R(acc) J^old is theta + det * acc. -/
theorem signed_rotation_step {A : Type*} [AddCommGroup A]
    (eps rev : Bool) (theta acc : A) :
    signAct (signFlip eps rev) (theta + signAct rev acc) =
      signAct (signFlip eps rev) theta + signAct eps acc := by
  cases eps <;> cases rev <;> simp [signAct, signFlip] <;> ac_rfl

/-- Reversing a link reverses traversal and inverts its isometry, leaving
the signed contribution unchanged. -/
theorem signed_rotation_reverse {A : Type*} [AddCommGroup A]
    (eps rev : Bool) (theta : A) :
    signAct (!eps) (- signAct rev theta) =
      signAct (signFlip eps rev) theta := by
  cases eps <;> cases rev <;> simp [signAct, signFlip]

/-- The two sides of every band are assigned to circuits, possibly the
same circuit. No orientability of the material graph is used. -/
def circuitAngle {A : Type*} [AddCommGroup A] {m k : ℕ}
    (circuit : Fin m → Bool → Fin k) (contrib : Fin m → Bool → A)
    (c : Fin k) : A :=
  ∑ e : Fin m, ((if c = circuit e false then contrib e false else 0) +
    (if c = circuit e true then contrib e true else 0))

theorem circuit_angle_cancel {A : Type*} [AddCommGroup A] {m k : ℕ}
    (circuit : Fin m → Bool → Fin k) (contrib : Fin m → Bool → A)
    (h : ∀ e, contrib e true = -contrib e false) :
    (∑ c : Fin k, circuitAngle circuit contrib c) = 0 := by
  classical
  unfold circuitAngle
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro e _
  rw [Finset.sum_add_distrib]
  simp [h e]

theorem no_unique_nonzero_circuit {A : Type*} [AddCommGroup A] {k : ℕ}
    (angle : Fin k → A) (h : (∑ c : Fin k, angle c) = 0)
    (c : Fin k) (hother : ∀ d, d ≠ c → angle d = 0) : angle c = 0 := by
  classical
  have hs : (∑ d : Fin k, angle d) = angle c := by
    apply Finset.sum_eq_single c
    · intro d _ hd
      exact hother d hd
    · intro hc
      exact (hc (Finset.mem_univ c)).elim
  exact hs.symm.trans h

theorem circuit_angle_nonzero_impossible {A : Type*} [AddCommGroup A] {m k : ℕ}
    (circuit : Fin m → Bool → Fin k) (contrib : Fin m → Bool → A)
    (h : ∀ e, contrib e true = -contrib e false)
    (c : Fin k) (hother : ∀ d, d ≠ c → circuitAngle circuit contrib d = 0) :
    circuitAngle circuit contrib c = 0 :=
  no_unique_nonzero_circuit _ (circuit_angle_cancel circuit contrib h) c hother

/-- Edge, incident attachment, endpoint on that attachment. Distinct flags
are never identified merely because their physical points coincide. -/
abbrev EndpointFlag {D : Three} (G : MaterialGraph D) :=
  Fin G.edgeCount × Bool × Bool

def flagPoint {D : Three} (G : MaterialGraph D) (f : EndpointFlag G) : Plane :=
  arcEnd (G.attachment f.1 f.2.1) f.2.2

def flagVertex {D : Three} (G : MaterialGraph D) (f : EndpointFlag G) :
    Fin G.vertexCount :=
  G.endpoint f.1 f.2.1

/-- Finite circuits are built from the two fixed-point-free involutions.
The matching involution is tied to the actual endpoint isometry, and a gap
connects endpoints at the same material vertex and intrinsic point.
Ordering/minimality and existence of this structure remain geometric duties. -/
structure EndpointCircuits {D : Three} (G : MaterialGraph D) where
  gapMate : EndpointFlag G → EndpointFlag G
  matchMate : EndpointFlag G → EndpointFlag G
  gapInvolution : Function.Involutive gapMate
  matchInvolution : Function.Involutive matchMate
  gapFree : ∀ f, gapMate f ≠ f
  matchEdge : ∀ f, (matchMate f).1 = f.1
  matchSide : ∀ f, (matchMate f).2.1 = !f.2.1
  matchActual : ∀ f, f.2.1 = false →
    G.transport f.1 (flagPoint G f) = flagPoint G (matchMate f)
  gapVertex : ∀ f, flagVertex G (gapMate f) = flagVertex G f
  gapPoint : ∀ f, flagPoint G (gapMate f) = flagPoint G f
  gapRepresentative : Finset (EndpointFlag G)
  gapRepresentativeExact : ∀ f, f ∈ gapRepresentative ↔ gapMate f ∉ gapRepresentative
  circuitCount : ℕ
  circuitOf : EndpointFlag G → Fin circuitCount
  circuitSurj : Function.Surjective circuitOf
  circuitExact : ∀ f g, circuitOf f = circuitOf g ↔
    Relation.ReflTransGen (fun x y => y = gapMate x ∨ y = matchMate x) f g
  departure : EndpointFlag G → Bool
  departureGap : ∀ f, departure (gapMate f) = !departure f
  departureMatch : ∀ f, departure (matchMate f) = !departure f

def EndpointCircuits.internalCount {D : Three} {G : MaterialGraph D}
    (C : EndpointCircuits G) : ℕ :=
  (C.gapRepresentative.filter
    (fun f => G.color f.1 = G.color (C.gapMate f).1)).card

def EndpointCircuits.bandCircuit {D : Three} {G : MaterialGraph D}
    (C : EndpointCircuits G) (e : Fin G.edgeCount) (b : Bool) :
    Fin C.circuitCount :=
  C.circuitOf (e, false, b)

/-! The recurrent support is defined on six owner/phase charts, without
identifying equal geometric positions of different pieces or phases. -/
def phaseVisits {D : Three} {I : Incidence D} {F : Skeleton I}
    (R : SimpleRay F) (i : Fin 3) (c : Placement) (n : ℕ) : Set Plane :=
  {p | ∃ j : ℕ, n ≤ j ∧ (R.visit j).atPoint.owner = i ∧
    (R.visit j).next = c ∧ p = (R.visit j).atPoint.point}

def phaseTail {D : Three} {I : Incidence D} {F : Skeleton I}
    (R : SimpleRay F) (i : Fin 3) (c : Placement) (n : ℕ) : Set Plane :=
  closure (phaseVisits R i c n)

def phaseCore {D : Three} {I : Incidence D} {F : Skeleton I}
    (R : SimpleRay F) (i : Fin 3) (c : Placement) : Set Plane :=
  ⋂ n : ℕ, phaseTail R i c n

theorem phaseTail_antitone {D : Three} {I : Incidence D} {F : Skeleton I}
    (R : SimpleRay F) (i : Fin 3) (c : Placement) :
    Antitone (phaseTail R i c) := by
  intro m n hmn
  apply closure_mono
  rintro p ⟨j, hj, ho, hc, hp⟩
  exact ⟨j, hmn.trans hj, ho, hc, hp⟩

theorem phaseTail_boundary {D : Three} {I : Incidence D} {F : Skeleton I}
    (R : SimpleRay F) (i : Fin 3) (c : Placement) (n : ℕ) :
    phaseTail R i c n ⊆ frontier (D.pieces i) := by
  apply closure_minimal _ isClosed_frontier
  rintro p ⟨j, _, ho, _, hp⟩
  rw [hp, ← ho]
  exact (R.visit j).atPoint.onBoundary

theorem phaseCore_closed {D : Three} {I : Incidence D} {F : Skeleton I}
    (R : SimpleRay F) (i : Fin 3) (c : Placement) :
    IsClosed (phaseCore R i c) :=
  isClosed_iInter fun _ => isClosed_closure

theorem phaseCore_boundary {D : Three} {I : Incidence D} {F : Skeleton I}
    (R : SimpleRay F) (i : Fin 3) (c : Placement) :
    phaseCore R i c ⊆ frontier (D.pieces i) :=
  (iInter_subset (phaseTail R i c) 0).trans (phaseTail_boundary R i c 0)

/-- Alpha's compact boundary is the explicit topological input. A chart
visited arbitrarily late has a nonempty compact tail intersection. -/
theorem phaseCore_nonempty {D : Three} {I : Incidence D} {F : Skeleton I}
    (R : SimpleRay F) (i : Fin 3) (c : Placement)
    (hc : IsCompact (frontier (D.pieces i)))
    (hv : ∀ n, (phaseVisits R i c n).Nonempty) :
    (phaseCore R i c).Nonempty := by
  apply IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    (phaseTail R i c)
  · intro n
    exact phaseTail_antitone R i c (Nat.le_succ n)
  · intro n
    exact (hv n).mono subset_closure
  · exact hc.of_isClosed_subset isClosed_closure (phaseTail_boundary R i c 0)
  · intro _
    exact isClosed_closure

theorem phaseCore_compact {D : Three} {I : Incidence D} {F : Skeleton I}
    (R : SimpleRay F) (i : Fin 3) (c : Placement)
    (hc : IsCompact (frontier (D.pieces i))) :
    IsCompact (phaseCore R i c) :=
  hc.of_isClosed_subset (phaseCore_closed R i c) (phaseCore_boundary R i c)

def phaseOfBit (b : Bool) : Placement :=
  if b then .target else .source

theorem phaseOfBit_phaseBit (c : Placement) : phaseOfBit (phaseBit c) = c := by
  cases c <;> rfl

/-- Among the six owner/phase charts at least one is visited arbitrarily
late. This does not need a measure or a recurrence hypothesis. -/
theorem some_phase_frequently_visited {D : Three} {I : Incidence D} {F : Skeleton I}
    (R : SimpleRay F) :
    ∃ (i : Fin 3) (c : Placement), ∀ n, (phaseVisits R i c n).Nonempty := by
  classical
  by_contra h
  have hcut : ∀ k : Fin 3 × Bool, ∃ n, ¬ (phaseVisits R k.1 (phaseOfBit k.2) n).Nonempty := by
    intro k
    by_contra hn
    apply h
    refine ⟨k.1, phaseOfBit k.2, ?_⟩
    intro n
    by_contra hc
    exact hn ⟨n, hc⟩
  choose N hN using hcut
  let n : ℕ := Finset.univ.sup N
  let k : Fin 3 × Bool := ((R.visit n).atPoint.owner, phaseBit (R.visit n).next)
  have hn : N k ≤ n := Finset.le_sup (Finset.mem_univ k)
  apply hN k
  refine ⟨(R.visit n).atPoint.point, n, hn, rfl, ?_, rfl⟩
  exact (phaseOfBit_phaseBit (R.visit n).next).symm

theorem some_phaseCore_nonempty {D : Three} {I : Incidence D} {F : Skeleton I}
    (R : SimpleRay F) (hc : ∀ i, IsCompact (frontier (D.pieces i))) :
    ∃ (i : Fin 3) (c : Placement), (phaseCore R i c).Nonempty := by
  obtain ⟨i, c, hv⟩ := some_phase_frequently_visited R
  exact ⟨i, c, phaseCore_nonempty R i c (hc i) hv⟩

/-- At an ordinary local branch where the destination owner is fixed,
the actual isometry sends phase-tail limit points to phase-tail limit
points. Local branch existence is the geometric seam input. -/
theorem phaseCore_forward {D : Three} {I : Incidence D} {F : Skeleton I}
    (R : SimpleRay F) (i k : Fin 3) (c : Placement) (U : Set Plane)
    (hu : IsOpen U)
    (hbranch : ∀ n, (R.visit n).atPoint.owner = i → (R.visit n).next = c →
      (R.visit n).atPoint.point ∈ U → (R.visit (n+1)).atPoint.owner = k)
    {x : Plane} (hx : x ∈ phaseCore R i c) (hxU : x ∈ U) :
    ordinaryTransport D c i k x ∈ phaseCore R k c.other := by
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hu x hxU
  apply Set.mem_iInter.mpr
  intro n
  have hxn : x ∈ phaseTail R i c n := Set.mem_iInter.mp hx n
  apply Metric.mem_closure_iff.mpr
  intro ε hε
  obtain ⟨p, hp, hd⟩ := Metric.mem_closure_iff.mp hxn (min ε δ) (lt_min hε hδ)
  obtain ⟨j, hj, ho, hc, he⟩ := hp
  have hpU : p ∈ U := hball (by
    rw [Metric.mem_ball, dist_comm]
    exact lt_of_lt_of_le hd (min_le_right ε δ))
  have hk : (R.visit (j+1)).atPoint.owner = k := hbranch j ho hc (he ▸ hpU)
  have hmove := ordinaryTransport_point (R.step j)
  rw [hc, ho, hk, ← he] at hmove
  refine ⟨ordinaryTransport D c i k p, ⟨j+1, by omega, hk, ?_, hmove⟩, ?_⟩
  · rw [R.flip j, hc]
  · rw [(ordinaryTransport D c i k).isometry.dist_eq]
    exact lt_of_lt_of_le hd (min_le_left ε δ)

/-- The corresponding inverse-invariance statement uses visits at least
one step later, so no initial point of the ray is used as a predecessor. -/
theorem phaseCore_backward {D : Three} {I : Incidence D} {F : Skeleton I}
    (R : SimpleRay F) (i k : Fin 3) (c : Placement) (U : Set Plane)
    (hu : IsOpen U)
    (hbranch : ∀ n, (R.visit (n+1)).atPoint.owner = i → (R.visit (n+1)).next = c →
      (R.visit (n+1)).atPoint.point ∈ U → (R.visit n).atPoint.owner = k)
    {x : Plane} (hx : x ∈ phaseCore R i c) (hxU : x ∈ U) :
    ordinaryTransport D c.other i k x ∈ phaseCore R k c.other := by
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hu x hxU
  apply Set.mem_iInter.mpr
  intro n
  have hxn : x ∈ phaseTail R i c (n+1) := Set.mem_iInter.mp hx (n+1)
  apply Metric.mem_closure_iff.mpr
  intro ε hε
  obtain ⟨p, hp, hd⟩ := Metric.mem_closure_iff.mp hxn (min ε δ) (lt_min hε hδ)
  obtain ⟨j, hj, ho, hc, he⟩ := hp
  have hpU : p ∈ U := hball (by
    rw [Metric.mem_ball, dist_comm]
    exact lt_of_lt_of_le hd (min_le_right ε δ))
  have hj' : (j-1)+1 = j := by omega
  have ho' : (R.visit ((j-1)+1)).atPoint.owner = i := by rw [hj']; exact ho
  have hc' : (R.visit ((j-1)+1)).next = c := by rw [hj']; exact hc
  have hU' : (R.visit ((j-1)+1)).atPoint.point ∈ U := by rw [hj', ← he]; exact hpU
  have hk := hbranch (j-1) ho' hc' hU'
  have hprev : (R.visit (j-1)).next = c.other := by
    have hf := R.flip (j-1)
    rw [hc'] at hf
    have hh := congrArg Placement.other hf
    simpa only [other_other] using hh.symm
  have hmove := ordinaryTransport_point (ordinary_symm (R.step (j-1)))
  rw [hprev, ho', hk, hj', ← he] at hmove
  refine ⟨ordinaryTransport D c.other i k p,
    ⟨j-1, by omega, hk, hprev, hmove⟩, ?_⟩
  rw [(ordinaryTransport D c.other i k).isometry.dist_eq]
  exact lt_of_lt_of_le hd (min_le_left ε δ)

/-- The geometric support before the rank calculation. This is indexed by
the same ray as the shared recurrent core. The actual maps at endpoints
and the two ordered partitions are not forgotten. -/
structure MaterialCertificate {D : Three} {I : Incidence D} {F : Skeleton I}
    (R : SimpleRay F) (G : MaterialGraph D) : Prop where
  nonempty : 0 < G.vertexCount
  connected : G.Connected
  projectedSupport : ∀ i : Fin 3,
    {p : Plane | ∃ v, (G.arc v).owner = i ∧ p ∈ (G.arc v).arc.carrier} =
      phaseCore R i .source ∪ phaseCore R i .target
  twoPartitions : ∀ v c, G.colorUnion v c = (G.arc v).arc.carrier
  separateArcs : ∀ v w, v ≠ w → (G.arc v).owner = (G.arc w).owner →
    Disjoint (arcOpen (G.arc v).arc) (G.arc w).arc.carrier
  partitionDisjoint : ∀ e f b d,
    (e, b) ≠ (f, d) → G.color e = G.color f →
    G.endpoint e b = G.endpoint f d →
    Disjoint (arcOpen (G.attachment e b)) (G.attachment f d).carrier
  attachmentInterval : ∀ e b, ∃ l r : ↥(Set.Icc (0 : ℝ) 1), l < r ∧
    (G.attachment e b).carrier =
      (G.arc (G.endpoint e b)).arc.point '' {t | l ≤ t ∧ t ≤ r}
  endpointMatch : ∀ e, ∃ flip : Bool, ∀ b,
    G.transport e (arcEnd (G.attachment e false) b) =
      arcEnd (G.attachment e true) (if flip then !b else b)
  ordinaryInterior : ∀ e b x, x ∈ arcOpen (G.attachment e b) →
    x ∉ I.marks (G.color e) (G.arc (G.endpoint e b)).owner
  noLinearSubarc : ∀ v (a : IntrinsicArc D), a.owner = (G.arc v).owner →
    a.arc.carrier ⊆ (G.arc v).arc.carrier → ¬ a.arc.IsStraight
  denseVisits : ∀ v n,
    closure {p : Plane | ∃ j : ℕ, n ≤ j ∧
      (R.visit j).atPoint.owner = (G.arc v).owner ∧
      p = (R.visit j).atPoint.point ∧ p ∈ (G.arc v).arc.carrier} =
      (G.arc v).arc.carrier
  eventual : ∃ n : ℕ, ∀ j : ℕ, n ≤ j → ∃ v,
    (R.visit j).atPoint.owner = (G.arc v).owner ∧
      (R.visit j).atPoint.point ∈ (G.arc v).arc.carrier
  actualRaySteps : ∃ n : ℕ, ∀ j : ℕ, n ≤ j →
    ∃ e b, G.color e = (R.visit j).next ∧
      (R.visit j).atPoint.owner = (G.arc (G.endpoint e b)).owner ∧
      (R.visit (j+1)).atPoint.owner = (G.arc (G.endpoint e (!b))).owner ∧
      (R.visit j).atPoint.point ∈ arcOpen (G.attachment e b) ∧
      (R.visit (j+1)).atPoint.point ∈ arcOpen (G.attachment e (!b)) ∧
      (if b then G.transport e (R.visit (j+1)).atPoint.point =
          (R.visit j).atPoint.point
        else G.transport e (R.visit j).atPoint.point =
          (R.visit (j+1)).atPoint.point)

/-- Numeric conclusions of the still-to-be-constructed endpoint circuits.
These are explicit proof obligations; no claim is made that the numbers
alone certify the geometry. -/
structure GapCount {D : Three} (G : MaterialGraph D) where
  gaps : ℕ
  ports : ℕ
  paired : ℕ
  marked : ℕ
  positive : 0 < gaps
  degreeIdentity : gaps + 2 * G.vertexCount = 2 * G.edgeCount
  portIdentity : 2 * ports = 2 * paired + marked + gaps
  incidenceInjection : gaps ≤ marked
  markedBound : marked ≤ 4
  excludeFour : gaps ≠ 4

theorem rankTwo_of_gapCount {D : Three} {G : MaterialGraph D}
    (C : GapCount G) : G.RankTwo :=
  (rank_count G.vertexCount G.edgeCount C.gaps C.ports C.paired C.marked
    C.positive C.degreeIdentity C.portIdentity C.incidenceInjection
    C.markedBound C.excludeFour).2.1

def recurrentCore_of_certificates {D : Three} {I : Incidence D} {F : Skeleton I}
    {R : SimpleRay F} {G : MaterialGraph D}
    (M : MaterialCertificate R G) (C : GapCount G) : RecurrentCore R where
  graph := G
  nonempty := M.nonempty
  connected := M.connected
  rank := rankTwo_of_gapCount C
  twoPartitions := M.twoPartitions
  denseVisits := M.denseVisits
  eventual := M.eventual

/-- Proposed stronger handoff to Gamma: the same graph and same ray have
the attachment correspondence, rather than an unrelated abstract graph. -/
structure CertifiedCore {D : Three} {I : Incidence D} {F : Skeleton I}
    (R : SimpleRay F) where
  graph : MaterialGraph D
  material : MaterialCertificate R graph
  circuits : EndpointCircuits graph
  counts : GapCount graph
  countsMatch : counts.gaps = circuits.internalCount

def CertifiedCore.toRecurrentCore {D : Three} {I : Incidence D}
    {F : Skeleton I} {R : SimpleRay F} (C : CertifiedCore R) : RecurrentCore R :=
  recurrentCore_of_certificates C.material C.counts

def RankReduction : Prop :=
  ∀ (D : Three) (I : Incidence D) (F : Skeleton I) (R : SimpleRay F),
    Nonempty (RecurrentCore R)

def Deliverables : Prop := BuildSkeleton ∧ InfiniteRay ∧ RankReduction

/-- Strengthened scope: only the skeleton actually produced by the
construction, and a ray of that skeleton, enter the recurrence proof. -/
def CertifiedInfiniteRay : Prop :=
  ∀ (D : Three) (I : Incidence D) (F : Skeleton I),
    SkeletonCertificate F → ¬ FiniteResidual F → Nonempty (SimpleRay F)

def CertifiedRankReduction : Prop :=
  ∀ (D : Three) (I : Incidence D) (F : Skeleton I),
    SkeletonCertificate F → ∀ R : SimpleRay F, Nonempty (CertifiedCore R)

theorem certifiedInfiniteRay_of_local
    (h : ∀ (D : Three) (I : Incidence D), LocalContactUnique I) :
    CertifiedInfiniteRay := by
  intro D I F C hf
  exact infiniteRay_of_local C (h D I) hf

theorem certifiedInfiniteRay_of_orbitConstruction
    (h : ∀ (D : Three) (I : Incidence D) (F : Skeleton I),
      SkeletonCertificate F → Nonempty (OrbitSaturation F)) :
    CertifiedInfiniteRay := by
  intro D I F C hf
  obtain ⟨E⟩ := h D I F C
  exact infiniteRay_of_orbits E hf

/-- Integration adapter without weakening the finite or infinite branch:
all users of the skeleton receive its actual certificate. -/
theorem exclude_three_certified (a : CutExtraction) (b : CertifiedBuildSkeleton)
    (d : ∀ (D : Three) (I : Incidence D) (F : Skeleton I),
      SkeletonCertificate F → FiniteResidual F → False)
    (g : CertifiedInfiniteRay) (r : CertifiedRankReduction)
    (terminal : ∀ (D : Three) (I : Incidence D) (F : Skeleton I)
      (R : SimpleRay F), CertifiedCore R → False) : Three → False := by
  intro D
  obtain ⟨I⟩ := a D
  obtain ⟨F, C⟩ := b D I
  by_cases hf : FiniteResidual F
  · exact d D I F C hf
  · obtain ⟨R⟩ := g D I F C hf
    obtain ⟨G⟩ := r D I F C R
    exact terminal D I F R G

#print axioms ordinaryTransport_unique
#print axioms ordinaryTransport_point
#print axioms walk_repeat
#print axioms finite_range_of_repeat
#print axioms injective_walk_of_infinite
#print axioms finite_seed_union
#print axioms finite_or_hits_exception
#print axioms exceptional_value_of_hit
#print axioms finite_exceptional_values
#print axioms finite_reachable_by_size
#print axioms finite_gap_family
#print axioms infiniteRay_of_orbits
#print axioms finite_initialStates
#print axioms localCover_eq
#print axioms orbitSaturation_of_local
#print axioms infiniteRay_of_local
#print axioms certifiedInfiniteRay_of_local
#print axioms attachment_physical
#print axioms attachment_ordinary
#print axioms rank_count
#print axioms signed_endpoint_cancel
#print axioms signed_rotation_step
#print axioms signed_rotation_reverse
#print axioms circuit_angle_cancel
#print axioms circuit_angle_nonzero_impossible
#print axioms phaseTail_antitone
#print axioms phaseCore_nonempty
#print axioms phaseCore_compact
#print axioms some_phaseCore_nonempty
#print axioms phaseCore_forward
#print axioms phaseCore_backward
#print axioms rankTwo_of_gapCount
#print axioms recurrentCore_of_certificates
#print axioms exclude_three_certified

end CurvedDudeney.Beta
