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
    simpa only [Nat.add_succ, walk] using congrArg f ih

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
  refine ⟨{ visit := walk E.advance s, injective := inj, step := ?_,
    flip := ?_, inResidual := ?_ }⟩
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
    simp [physical, attachmentPoint, hc, ht]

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
  cases eps <;> cases rev <;> simp [signAct, signFlip, neg_add]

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

/-- The geometric support before the rank calculation. This is indexed by
the same ray as the shared recurrent core. The actual maps at endpoints
and the two ordered partitions are not forgotten. -/
structure MaterialCertificate {D : Three} {I : Incidence D} {F : Skeleton I}
    (R : SimpleRay F) (G : MaterialGraph D) : Prop where
  nonempty : 0 < G.vertexCount
  connected : G.Connected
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

#print axioms walk_repeat
#print axioms finite_range_of_repeat
#print axioms injective_walk_of_infinite
#print axioms finite_seed_union
#print axioms finite_or_hits_exception
#print axioms exceptional_value_of_hit
#print axioms finite_exceptional_values
#print axioms infiniteRay_of_orbits
#print axioms attachment_physical
#print axioms attachment_ordinary
#print axioms rank_count
#print axioms signed_endpoint_cancel
#print axioms signed_rotation_step
#print axioms signed_rotation_reverse
#print axioms circuit_angle_cancel
#print axioms circuit_angle_nonzero_impossible
#print axioms rankTwo_of_gapCount
#print axioms recurrentCore_of_certificates
#print axioms exclude_three_certified

end CurvedDudeney.Beta
