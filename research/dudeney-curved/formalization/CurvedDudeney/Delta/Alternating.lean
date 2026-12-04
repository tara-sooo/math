import CurvedDudeney.Finite

set_option autoImplicit false
noncomputable section
namespace CurvedDudeney.Delta

/-- Iterate a total map; the finite alternating walk is not postulated. -/
def iterateMap {X : Type} (f : X → X) : ℕ → X → X
  | 0, x => x
  | n+1, x => f (iterateMap f n x)

theorem iterateMap_add {X : Type} (f : X → X) (n m : ℕ) (x : X) :
    iterateMap f (n+m) x = iterateMap f n (iterateMap f m x) := by
  induction n with
  | zero => simp [iterateMap]
  | succ n ih => simp [Nat.succ_add, iterateMap, ih]

theorem iterateMap_injective {X : Type} (f : X → X)
    (hf : Function.Injective f) (n : ℕ) : Function.Injective (iterateMap f n) := by
  induction n with
  | zero => exact fun _ _ h => h
  | succ n ih => exact hf.comp ih

/-- Pigeonhole and injectivity give an actual return, not only an eventual
repetition. The cardinality proof is valid also for the empty finite type
(the point x is then impossible). -/
theorem iterateMap_periodic {X : Type} [Fintype X] (f : X → X)
    (hf : Function.Injective f) (x : X) :
    ∃ n : ℕ, 0 < n ∧ iterateMap f n x = x := by
  classical
  let g : Fin (Fintype.card X + 1) → X := fun i => iterateMap f i.val x
  have hni : ¬ Function.Injective g := by
    intro hg
    have hcard := Fintype.card_le_of_injective g hg
    simp only [Fintype.card_fin] at hcard
    omega
  have hw : ∃ a b : Fin (Fintype.card X + 1), g a = g b ∧ a ≠ b := by
    by_contra h
    apply hni
    intro a b hab
    by_contra hne
    exact h ⟨a, b, hab, hne⟩
  obtain ⟨a, b, hab, hne⟩ := hw
  have habval : a.val ≠ b.val := fun he => hne (Fin.ext he)
  have cancel : ∀ i j : ℕ, i < j → iterateMap f i x = iterateMap f j x →
      ∃ n : ℕ, 0 < n ∧ iterateMap f n x = x := by
    intro i j hij he
    have heq : j = i + (j-i) := by omega
    have hh : iterateMap f i x = iterateMap f i (iterateMap f (j-i) x) := calc
      _ = iterateMap f j x := he
      _ = iterateMap f (i+(j-i)) x := congrArg (fun z => iterateMap f z x) heq
      _ = _ := iterateMap_add f i (j-i) x
    exact ⟨j-i, by omega, ((iterateMap_injective f hf i) hh).symm⟩
  rcases lt_or_gt_of_ne habval with h | h
  · exact cancel a.val b.val h hab
  · exact cancel b.val a.val h hab.symm

/-- C is the cross-placement congruence; I is overlap, including its
fixed occurrences. The walk always starts with C. -/
def alternatingWalk {X : Type} (C I : X → X) (x : X) (n : ℕ) : X :=
  if n % 2 = 0 then iterateMap (I ∘ C) (n/2) x
  else C (iterateMap (I ∘ C) (n/2) x)

theorem alternatingWalk_zero {X : Type} (C I : X → X) (x : X) :
    alternatingWalk C I x 0 = x := rfl

theorem alternatingWalk_step {X : Type} (C I : X → X) (x : X) (n : ℕ) :
    alternatingWalk C I x (n+1) =
      (if n % 2 = 0 then C (alternatingWalk C I x n) else I (alternatingWalk C I x n)) := by
  by_cases h : n % 2 = 0
  · have hodd : (n+1) % 2 ≠ 0 := by omega
    have hdiv : (n+1)/2 = n/2 := by omega
    simp [alternatingWalk, h, hodd, hdiv]
  · have heven : (n+1) % 2 = 0 := by omega
    have hdiv : (n+1)/2 = n/2 + 1 := by omega
    simp [alternatingWalk, h, heven, hdiv, iterateMap]

/-- On an odd-length alternating path the reverse walk has exactly the
same step schedule. This proof does not use geometric coordinates. -/
theorem alternatingWalk_reverse {X : Type} (C I : X → X)
    (hC : Function.Involutive C) (hI : Function.Involutive I)
    (x : X) (n : ℕ) (hn : n % 2 = 1) (j : ℕ) (hj : j ≤ n) :
    alternatingWalk C I (alternatingWalk C I x n) j =
      alternatingWalk C I x (n-j) := by
  induction j with
  | zero => simp [alternatingWalk_zero]
  | succ j ih =>
    rw [alternatingWalk_step, ih (by omega)]
    have hk : n - (j+1) + 1 = n-j := by omega
    have hp : (n - (j+1)) % 2 = j % 2 := by omega
    have h := alternatingWalk_step C I x (n-(j+1))
    rw [hk, hp] at h
    by_cases he : j % 2 = 0
    · simp only [if_pos he] at h ⊢
      rw [h, hC]
    · simp only [if_neg he] at h ⊢
      rw [h, hI]

/-- A first stop has odd length and no fixed occurrence in its interior.
It is constructed below from finiteness and the two involutions. -/
structure FirstStop {X : Type} (C I : X → X) (x : X) where
  length : ℕ
  odd : length % 2 = 1
  last : I (alternatingWalk C I x length) = alternatingWalk C I x length
  interior : ∀ j, 0 < j → j < length →
    I (alternatingWalk C I x j) ≠ alternatingWalk C I x j

theorem firstStop_nonempty {X : Type} [Fintype X] (C I : X → X)
    (hC : Function.Involutive C) (hI : Function.Involutive I) (x : X)
    (hx : I x = x) : Nonempty (FirstStop C I x) := by
  classical
  let f := I ∘ C
  obtain ⟨n, hn, hreturn⟩ :=
    iterateMap_periodic f (hI.injective.comp hC.injective) x
  have hperiod : I (C (iterateMap f (n-1) x)) = x := by
    have heq : n-1+1 = n := by omega
    calc
      _ = iterateMap f (n-1+1) x := rfl
      _ = iterateMap f n x := congrArg (fun j => iterateMap f j x) heq
      _ = x := hreturn
  have hend : C (iterateMap f (n-1) x) = x := calc
    _ = I (I (C (iterateMap f (n-1) x))) := (hI _).symm
    _ = I x := congrArg I hperiod
    _ = x := hx
  let P := fun k : ℕ => I (C (iterateMap f k x)) = C (iterateMap f k x)
  have hex : ∃ k, P k := ⟨n-1, by
    change I (C (iterateMap f (n-1) x)) = C (iterateMap f (n-1) x)
    rw [hend, hx]⟩
  let k := Nat.find hex
  have hlast : P k := Nat.find_spec hex
  have hmin : ∀ j < k, ¬ P j := by
    intro j hj hj'
    have hh := Nat.find_min' hex hj'
    exact (not_le_of_gt hj) hh
  refine ⟨⟨2*k+1, by omega, ?_, ?_⟩⟩
  · have hodd : (2*k+1) % 2 ≠ 0 := by omega
    have hdiv : (2*k+1)/2 = k := by omega
    simpa [alternatingWalk, hodd, hdiv, f, P] using hlast
  · intro j hj0 hj
    by_cases heven : j % 2 = 0
    · have hprev : j/2-1 < k := by omega
      have heq : j/2 = (j/2-1)+1 := by omega
      have hwalk : alternatingWalk C I x j = I (C (iterateMap f (j/2-1) x)) := calc
        _ = iterateMap f (j/2) x := by simp [alternatingWalk, heven, f]
        _ = iterateMap f ((j/2-1)+1) x :=
          congrArg (fun a => iterateMap f a x) heq
        _ = _ := rfl
      intro h
      rw [hwalk, hI] at h
      exact hmin (j/2-1) hprev h.symm
    · have hprev : j/2 < k := by omega
      intro h
      exact hmin (j/2) hprev (by simpa [alternatingWalk, heven, P, f] using h)

/-- The endpoint of a first-stop path is different from its initial leaf:
a self-return would give a fixed middle C step, or a fixed interior I step. -/
theorem FirstStop.end_ne {X : Type} {C I : X → X} {x : X}
    (p : FirstStop C I x) (hC : Function.Involutive C)
    (hI : Function.Involutive I) (freeC : ∀ y, C y ≠ y) :
    alternatingWalk C I x p.length ≠ x := by
  intro he
  let j := p.length/2
  have hodd := p.odd
  have hj : j ≤ p.length := by dsimp [j]; omega
  have hm : p.length-j = j+1 := by dsimp [j]; omega
  have hr := alternatingWalk_reverse C I hC hI x p.length p.odd j hj
  rw [he, hm, alternatingWalk_step] at hr
  by_cases heven : j % 2 = 0
  · exact freeC _ (by simpa [heven] using hr.symm)
  · have hj0 : 0 < j := by omega
    have hjlt : j < p.length := by omega
    exact p.interior j hj0 hjlt (by simpa [heven] using hr.symm)

theorem FirstStop.length_unique {X : Type} {C I : X → X} {x : X}
    (p q : FirstStop C I x) : p.length = q.length := by
  by_contra h
  rcases lt_or_gt_of_ne h with hlt | hgt
  · have ho := p.odd
    exact q.interior p.length (by omega) hlt p.last
  · have ho := q.odd
    exact p.interior q.length (by omega) hgt q.last

theorem FirstStop.reverse_end {X : Type} {C I : X → X} {x : X}
    (p : FirstStop C I x) (hC : Function.Involutive C)
    (hI : Function.Involutive I) :
    alternatingWalk C I (alternatingWalk C I x p.length) p.length = x := by
  rw [alternatingWalk_reverse C I hC hI x p.length p.odd p.length (le_refl _)]
  simp [alternatingWalk_zero]

def FirstStop.reverse {X : Type} {C I : X → X} {x : X}
    (p : FirstStop C I x) (hC : Function.Involutive C)
    (hI : Function.Involutive I) (hx : I x = x) :
    FirstStop C I (alternatingWalk C I x p.length) where
  length := p.length
  odd := p.odd
  last := by rw [p.reverse_end hC hI, hx]
  interior := by
    intro j hj0 hj
    rw [alternatingWalk_reverse C I hC hI x p.length p.odd j (by omega)]
    exact p.interior (p.length-j) (by omega) (by omega)

/-- The unique stopping length is independent of the existence witness. -/
def firstStop {X : Type} [Fintype X] (C I : X → X)
    (hC : Function.Involutive C) (hI : Function.Involutive I) (x : X)
    (hx : I x = x) : FirstStop C I x :=
  Classical.choice (firstStop_nonempty C I hC hI x hx)

abbrev FixedOf {X : Type} (I : X → X) := {x : X // I x = x}

def leafPartner {X : Type} [Fintype X] (C I : X → X)
    (hC : Function.Involutive C) (hI : Function.Involutive I)
    (x : FixedOf I) : FixedOf I :=
  let p := firstStop C I hC hI x.val x.property
  ⟨alternatingWalk C I x.val p.length, p.last⟩

theorem leafPartner_involutive {X : Type} [Fintype X] (C I : X → X)
    (hC : Function.Involutive C) (hI : Function.Involutive I) :
    Function.Involutive (leafPartner C I hC hI) := by
  intro x
  let p := firstStop C I hC hI x.val x.property
  let y := leafPartner C I hC hI x
  let q := firstStop C I hC hI y.val y.property
  let hr : FirstStop C I y.val := p.reverse hC hI x.property
  have hlen : q.length = p.length := q.length_unique hr
  apply Subtype.ext
  change alternatingWalk C I y.val q.length = x.val
  rw [hlen]
  exact p.reverse_end hC hI

theorem leafPartner_ne {X : Type} [Fintype X] (C I : X → X)
    (hC : Function.Involutive C) (hI : Function.Involutive I)
    (freeC : ∀ y, C y ≠ y) (x : FixedOf I) :
    leafPartner C I hC hI x ≠ x := by
  intro he
  exact (firstStop C I hC hI x.val x.property).end_ne hC hI freeC
    (congrArg Subtype.val he)

local instance : Fintype Placement where
  elems := {.source, .target}
  complete := by intro c; cases c <;> simp

theorem congruent_involutive {D : Three} {G : RetainedDiagram D} :
    Function.Involutive (@congruent D G) := by
  rintro ⟨c, i⟩
  cases c <;> rfl

theorem congruent_ne {D : Three} {G : RetainedDiagram D}
    (e : Occurrence G) : congruent e ≠ e := by
  rintro h
  have hh := congrArg Prod.fst h
  rcases e with ⟨c, i⟩
  cases c <;> contradiction

/-- The actual leaf partner on a retained diagram, forced by the
congruence and overlap involutions. -/
def occurrencePartner {D : Three} {G : RetainedDiagram D} (O : Overlap G)
    (x : FixedOf O.twin) : FixedOf O.twin :=
  leafPartner congruent O.twin congruent_involutive O.involution x

theorem occurrencePartner_involutive {D : Three} {G : RetainedDiagram D}
    (O : Overlap G) : Function.Involutive (occurrencePartner O) :=
  leafPartner_involutive congruent O.twin congruent_involutive O.involution

theorem occurrencePartner_ne {D : Three} {G : RetainedDiagram D}
    (O : Overlap G) (x : FixedOf O.twin) : occurrencePartner O x ≠ x :=
  leafPartner_ne congruent O.twin congruent_involutive O.involution congruent_ne x

def pathBit {D : Three} {G : RetainedDiagram D} (O : Overlap G)
    (x : Occurrence G) (b : Bool) : ℕ → Bool
  | 0 => b
  | n+1 =>
    if n % 2 = 0 then pathBit O x b n
    else if O.flip (alternatingWalk congruent O.twin x n) then !(pathBit O x b n)
    else pathBit O x b n

/-- Both bits are lifted along the same forced path. No separate
slot-level path or choice of a length-compatible partner is made. -/
def occurrencePath {D : Three} {G : RetainedDiagram D} (O : Overlap G)
    (x : FixedOf O.twin) : EdgePath O :=
  let p := firstStop congruent O.twin congruent_involutive O.involution x.val x.property
  { length := p.length
    oddLength := p.odd
    edge := alternatingWalk congruent O.twin x.val
    bit := fun n b => pathBit O x.val b n
    initialBit := fun _ => rfl
    firstLeaf := x.property
    lastLeaf := p.last
    interiorNotLeaf := p.interior
    step := fun j _ => alternatingWalk_step congruent O.twin x.val j
    bitStep := fun _ _ _ => rfl }

theorem occurrencePath_start {D : Three} {G : RetainedDiagram D}
    (O : Overlap G) (x : FixedOf O.twin) : (occurrencePath O x).edge 0 = x.val := rfl

theorem occurrencePath_finish {D : Three} {G : RetainedDiagram D}
    (O : Overlap G) (x : FixedOf O.twin) :
    (occurrencePath O x).edge (occurrencePath O x).length = (occurrencePartner O x).val := rfl

theorem occurrencePath_length_partner {D : Three} {G : RetainedDiagram D}
    (O : Overlap G) (x : FixedOf O.twin) :
    (occurrencePath O (occurrencePartner O x)).length = (occurrencePath O x).length := by
  let p := firstStop congruent O.twin congruent_involutive O.involution x.val x.property
  let y := occurrencePartner O x
  let q := firstStop congruent O.twin congruent_involutive O.involution y.val y.property
  let r : FirstStop congruent O.twin y.val :=
    p.reverse congruent_involutive O.involution x.property
  exact q.length_unique r

end CurvedDudeney.Delta
