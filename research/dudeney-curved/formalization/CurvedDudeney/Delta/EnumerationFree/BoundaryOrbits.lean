import CurvedDudeney.Delta.EnumerationFree.MotionWords

set_option autoImplicit false
noncomputable section
namespace CurvedDudeney.Delta
open EnumerationFree
open scoped Classical

section TwoInvolutions
variable {X : Type} (r s : X → X)

/-- A directed boundary step is crossing a band and switching sides at
its terminal disk. Crossing reverses the traversal. -/
theorem boundary_reverse_step (hr : Function.Involutive r) (hs : Function.Involutive s) (x : X) :
    (s ∘ r) (r ((s ∘ r) x)) = r x := by
  change s (r (r (s (r x)))) = r x
  rw [hr,hs]

theorem boundary_path_iterate {p : X → X} {x y : X}
    (h : Relation.ReflTransGen (fun a b => p a=b) x y) :
    ∃ n, iterateMap p n x=y := by
  induction h with
  | refl => exact ⟨0,rfl⟩
  | tail _ hstep ih =>
    obtain ⟨n,hn⟩ := ih
    exact ⟨n+1,by change p (iterateMap p n x)=_; rw [hn,hstep]⟩

/-- A reversing fixed-point-free pair of involutions produces two
distinct directed orbits per unoriented circuit. No assumption on the
length of a circuit (including the two-flag case) is needed. -/
theorem boundary_reverse_not_iterate (hr : Function.Involutive r) (hs : Function.Involutive s)
    (hr0 : ∀ x, r x≠x) (hs0 : ∀ x, s x≠x)
    (n : ℕ) (x : X) : r x≠iterateMap (s ∘ r) n x := by
  induction n using Nat.strong_induction_on generalizing x with
  | h n ih =>
    intro he
    cases n with
    | zero => exact hr0 x he
    | succ n =>
      cases n with
      | zero => exact hs0 (r x) he.symm
      | succ n =>
        let p := s ∘ r
        have hp : Function.Injective p := hs.injective.comp hr.injective
        have hstep : p (r (p x))=r x := boundary_reverse_step r s hr hs x
        have hiter : iterateMap p (n+2) x=p (iterateMap p n (p x)) := by
          calc
            _ = iterateMap p (n+1) (p x) := iterateMap_add p (n+1) 1 x
            _ = _ := rfl
        have hh : r (p x)=iterateMap p n (p x) := by
          apply hp
          exact hstep.trans (he.trans hiter)
        exact ih n (by omega) (p x) hh

theorem boundary_reverse_distinct (hr : Function.Involutive r) (hs : Function.Involutive s)
    (hr0 : ∀ x, r x≠x) (hs0 : ∀ x, s x≠x) (x : X) :
    ¬ Relation.ReflTransGen (fun a b => (s ∘ r) a=b) x (r x) := by
  intro h
  obtain ⟨n,hn⟩ := boundary_path_iterate h
  exact boundary_reverse_not_iterate r s hr hs hr0 hs0 n x hn.symm

end TwoInvolutions

section OrbitPairing
variable {X : Type} [Fintype X] (r s : X → X)

def boundaryPermutation (hr : Function.Involutive r) (hs : Function.Involutive s) : Equiv.Perm X :=
  (⟨r,r,hr,hr⟩ : Equiv.Perm X).trans ⟨s,s,hs,hs⟩

abbrev directedBoundaryPath (x y : X) : Prop :=
  Relation.ReflTransGen (fun a b => (s ∘ r) a=b) x y

theorem directedBoundary_reverse (hr : Function.Involutive r) (hs : Function.Involutive s) {x y : X}
    (h : directedBoundaryPath r s x y) :
    directedBoundaryPath r s (r x) (r y) := by
  induction h with
  | refl => exact .refl
  | @tail a b _ hab ih =>
    have hstep : (s ∘ r) (r b)=r a := by
      rw [← hab]
      exact boundary_reverse_step r s hr hs a
    have hrev := permutation_step_reverse (boundaryPermutation r s hr hs) (r b)
    change directedBoundaryPath r s ((s ∘ r) (r b)) (r b) at hrev
    rw [hstep] at hrev
    exact ih.trans hrev

/-- Each unoriented component consists of a directed orbit and its
reversed directed orbit. This applies to both actual flag models. -/
theorem boundary_two_orbits (hr : Function.Involutive r) (hs : Function.Involutive s) (x y : X) :
    Relation.ReflTransGen (fun a b => r a=b ∨ s a=b) x y ↔
      directedBoundaryPath r s x y ∨ directedBoundaryPath r s (r x) y := by
  constructor
  · intro h
    induction h with
    | refl => exact Or.inl .refl
    | @tail a b _ hab ih =>
      have step {u : X} (hu : directedBoundaryPath r s u a)
          (hv : u=x ∨ u=r x) : directedBoundaryPath r s x b ∨
            directedBoundaryPath r s (r x) b := by
        have hru := directedBoundary_reverse r s hr hs hu
        have hsb : (s ∘ r) (r a)=s a := by exact congrArg s (hr a)
        have hnext : directedBoundaryPath r s (r u) (s a) := hru.tail hsb
        have hb : directedBoundaryPath r s (r u) b := by
          rcases hab with h | h
          · rw [← h]
            exact hru
          · rw [← h]
            exact hnext
        rcases hv with h | h
        · exact Or.inr (h ▸ hb)
        · rw [h,hr] at hb
          exact Or.inl hb
      exact ih.elim (fun h => step h (Or.inl rfl)) (fun h => step h (Or.inr rfl))
  · have lift {u v : X} (h : directedBoundaryPath r s u v) :
        Relation.ReflTransGen (fun a b => r a=b ∨ s a=b) u v := by
      induction h with
      | refl => exact .refl
      | @tail a b _ hab ih =>
        exact (ih.tail (Or.inl rfl)).tail (Or.inr hab)
    rintro (h | h)
    · exact lift h
    · have hfirst : Relation.ReflTransGen (fun a b => r a=b ∨ s a=b) x (r x) := .single (Or.inl rfl)
      exact hfirst.trans (lift h)

theorem boundary_orbits_disjoint (hr : Function.Involutive r) (hs : Function.Involutive s)
    (hr0 : ∀ x, r x≠x) (hs0 : ∀ x, s x≠x)
    (x y : X) (h : directedBoundaryPath r s x y) :
    ¬ directedBoundaryPath r s (r x) y := by
  intro h'
  have hrev := permutation_path_symmetric (boundaryPermutation r s hr hs) h'
  exact boundary_reverse_distinct r s hr hs hr0 hs0 x (h.trans hrev)

end OrbitPairing

section ActualRibbon
variable {D : Three} {I : Incidence D} {F : Skeleton I}
  {W : WholeArcPartition F} {S : SynchronizedIncidence W} (E : ExteriorData S)

theorem exteriorFlag_bit_distinct (i j : Fin (2*E.m)) :
    exteriorFlag E i false ≠ exteriorFlag E j true := by
  intro h
  have hf := congrArg Prod.fst h
  change (E.leaf i).val=(E.leaf j).val at hf
  have hij : i=j := E.leaf.injective (Subtype.ext hf)
  subst j
  have hb := congrArg Prod.snd h
  change globalStartBit S (E.leaf i).val = !globalStartBit S (E.leaf i).val at hb
  cases hbit : globalStartBit S (E.leaf i).val <;> simp [hbit] at hb

theorem ribbonSwitch_ne (f : RibbonFlag S.diagram) : ribbonSwitch E f≠f := by
  by_cases h : S.overlap.twin f.1=f.1
  · obtain ⟨i,b,rfl⟩ := exteriorFlag_covers E f h
    cases b
    · rw [ribbonSwitch_start]
      exact Ne.symm (exteriorFlag_bit_distinct E i (E.next.symm i))
    · rw [ribbonSwitch_end]
      exact exteriorFlag_bit_distinct E (E.next i) i
  · intro he
    rw [ribbonSwitch_internal E f h] at he
    exact h (congrArg Prod.fst he)

theorem ribbonCross_ne (f : RibbonFlag S.diagram) :
    ribbonCross (S := S) f≠f := by
  intro h
  exact congruent_ne f.1 (congrArg Prod.fst h)

/-- Reversal of an actual full flag circuit, including internal slots. -/
theorem ribbonCircuit_reverse_step (f : RibbonFlag S.diagram) :
    ribbonCircuit E (ribbonCross (S := S) (ribbonCircuit E f))=
      ribbonCross (S := S) f :=
  boundary_reverse_step (ribbonCross (S := S)) (ribbonSwitch E)
    (ribbonCross_involutive (S := S)) (ribbonSwitch_involutive E) f

theorem ribbonCircuit_reverse_distinct (f : RibbonFlag S.diagram) :
    (certifiedRibbonIncidence E).circuitOf f ≠
      (certifiedRibbonIncidence E).circuitOf (ribbonCross (S := S) f) := by
  intro h
  have hp := ((certifiedRibbonIncidence E).circuitClass _ _).1 h
  exact boundary_reverse_distinct (ribbonCross (S := S)) (ribbonSwitch E)
    (ribbonCross_involutive (S := S)) (ribbonSwitch_involutive E)
    (ribbonCross_ne (S := S)) (ribbonSwitch_ne E) f hp

end ActualRibbon

section ExteriorRibbon
variable {D : Three} {I : Incidence D} {F : Skeleton I}
  {W : WholeArcPartition F} {S : SynchronizedIncidence W} (E : ExteriorData S)

abbrev ExteriorFlagType := Fin (2*E.m) × Bool

def exteriorFlagVertex (f : ExteriorFlagType E) : Fin (2*E.m) :=
  if f.2 then E.next f.1 else f.1

/-- The two switches on the compressed N band graph. -/
def exteriorCross (f : ExteriorFlagType E) : ExteriorFlagType E :=
  (E.mate f.1, f.2 != E.reverseEnds f.1)

def exteriorSwitch (f : ExteriorFlagType E) : ExteriorFlagType E :=
  if f.2 then (E.next f.1,false) else (E.next.symm f.1,true)

theorem exteriorCross_involutive : Function.Involutive (exteriorCross E) := by
  rintro ⟨i,b⟩
  apply Prod.ext
  · exact E.mate_involutive i
  · change ((b != E.reverseEnds i) != E.reverseEnds (E.mate i))=b
    rw [E.pairReverse]
    cases b <;> cases E.reverseEnds i <;> rfl

theorem exteriorSwitch_involutive : Function.Involutive (exteriorSwitch E) := by
  rintro ⟨i,b⟩
  cases b
  · simp [exteriorSwitch]
  · simp [exteriorSwitch]

theorem exteriorCross_ne (f : ExteriorFlagType E) : exteriorCross E f≠f := by
  intro h
  exact E.mate_ne f.1 (congrArg Prod.fst h)

theorem exteriorSwitch_ne (f : ExteriorFlagType E) : exteriorSwitch E f≠f := by
  rcases f with ⟨i,b⟩
  cases b <;> simp [exteriorSwitch]

def exteriorCircuit : ExteriorFlagType E → ExteriorFlagType E :=
  exteriorSwitch E ∘ exteriorCross E

theorem exteriorCircuit_reverse_distinct (f : ExteriorFlagType E) :
    ¬ Relation.ReflTransGen (fun a b => exteriorCircuit E a=b) f (exteriorCross E f) :=
  boundary_reverse_distinct (exteriorCross E) (exteriorSwitch E)
    (exteriorCross_involutive E) (exteriorSwitch_involutive E)
    (exteriorCross_ne E) (exteriorSwitch_ne E) f

theorem exteriorSwitch_vertex (f : ExteriorFlagType E) :
    exteriorFlagVertex E (exteriorSwitch E f)=exteriorFlagVertex E f := by
  rcases f with ⟨i,b⟩
  cases b <;> simp [exteriorSwitch,exteriorFlagVertex]

theorem exteriorCross_vertex (i : Fin (2*E.m)) (b : Bool) :
    exteriorFlagVertex E (exteriorCross E (i,b))=E.partnerVertex i b := rfl

theorem exteriorCircuit_class (f : ExteriorFlagType E) :
    (actualEndpointQuotient E).index (exteriorFlagVertex E (exteriorCircuit E f))=
      (actualEndpointQuotient E).index (exteriorFlagVertex E f) := by
  rcases f with ⟨i,b⟩
  change (actualEndpointQuotient E).index
    (exteriorFlagVertex E (exteriorSwitch E (exteriorCross E (i,b))))=_
  rw [exteriorSwitch_vertex,exteriorCross_vertex]
  exact (actualEndpoint_partner E i b).symm

/-- When the N bands preserve orientation, the coherent boundary
directions are the start flags. The actual successor is sigma pi. -/
theorem exteriorCircuit_coherent (h : ∀ i, E.reverseEnds i=true)
    (i : Fin (2*E.m)) : exteriorCircuit E (i,false)=(E.next (E.mate i),false) := by
  simp [exteriorCircuit,exteriorCross,exteriorSwitch,h]

/-- Undirected flag adjacency retains loops and parallel links. -/
def exteriorFlagLink (f g : ExteriorFlagType E) : Prop :=
  exteriorCross E f=g ∨ exteriorSwitch E f=g

theorem exteriorFlagLink_symm {f g : ExteriorFlagType E}
    (h : exteriorFlagLink E f g) : exteriorFlagLink E g f := by
  rcases h with h | h
  · exact Or.inl (by rw [← h,exteriorCross_involutive])
  · exact Or.inr (by rw [← h,exteriorSwitch_involutive])

theorem exteriorFlagLink_class {f g : ExteriorFlagType E}
    (h : exteriorFlagLink E f g) :
    (actualEndpointQuotient E).index (exteriorFlagVertex E f)=
      (actualEndpointQuotient E).index (exteriorFlagVertex E g) := by
  rcases h with rfl | rfl
  · rcases f with ⟨i,b⟩
    rw [exteriorCross_vertex]
    exact actualEndpoint_partner E i b
  · rw [exteriorSwitch_vertex]

theorem exteriorFlagPath_class {f g : ExteriorFlagType E}
    (h : Relation.ReflTransGen (exteriorFlagLink E) f g) :
    (actualEndpointQuotient E).index (exteriorFlagVertex E f)=
      (actualEndpointQuotient E).index (exteriorFlagVertex E g) := by
  induction h with
  | refl => rfl
  | tail _ hs ih => exact ih.trans (exteriorFlagLink_class E hs)

/-- Every flag is linked to the canonical start flag of its vertex.
No global orientation of N is required. -/
theorem exteriorFlag_to_vertex (f : ExteriorFlagType E) :
    Relation.ReflTransGen (exteriorFlagLink E) f (exteriorFlagVertex E f,false) := by
  rcases f with ⟨i,b⟩
  cases b
  · exact .refl
  · exact .single (Or.inr rfl)

theorem endpointRelation_flagPath {i j : Fin (2*E.m)}
    (h : E.endpointRelation i j) :
    Relation.ReflTransGen (exteriorFlagLink E) (i,false) (j,false) := by
  have step (k : Fin (2*E.m)) (b : Bool) :
      Relation.ReflTransGen (exteriorFlagLink E)
        (exteriorFlagVertex E (k,b),false) (E.partnerVertex k b,false) := by
    have h1 := symmetric_path (fun _ _ => exteriorFlagLink_symm E)
      (exteriorFlag_to_vertex E (k,b))
    have h2 : Relation.ReflTransGen (exteriorFlagLink E) (k,b) (exteriorCross E (k,b)) :=
      .single (Or.inl rfl)
    exact h1.trans (h2.trans (exteriorFlag_to_vertex E (exteriorCross E (k,b))))
  rcases h with ⟨k,b,rfl,rfl⟩ | ⟨k,b,rfl,rfl⟩
  · exact step k b
  · exact symmetric_path (fun _ _ => exteriorFlagLink_symm E) (step k b)

/-- The undirected compressed ribbon components are exactly the actual
endpoint classes, even in the nonorientable case. -/
theorem exteriorFlagPath_exact (f g : ExteriorFlagType E) :
    Relation.ReflTransGen (exteriorFlagLink E) f g ↔
    (actualEndpointQuotient E).index (exteriorFlagVertex E f)=
      (actualEndpointQuotient E).index (exteriorFlagVertex E g) := by
  constructor
  · exact exteriorFlagPath_class E
  · intro he
    have h := ((actualEndpointQuotient E).exactClass _ _).1 he
    have lift {i j : Fin (2*E.m)} (hij : Relation.ReflTransGen E.endpointRelation i j) :
        Relation.ReflTransGen (exteriorFlagLink E) (i,false) (j,false) := by
      induction hij with
      | refl => exact .refl
      | tail _ hs ih => exact ih.trans (endpointRelation_flagPath E hs)
    exact (exteriorFlag_to_vertex E f).trans
      ((lift h).trans (symmetric_path (fun _ _ => exteriorFlagLink_symm E) (exteriorFlag_to_vertex E g)))

end ExteriorRibbon
end CurvedDudeney.Delta
