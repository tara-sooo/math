import CurvedDudeney.Beta.RoundTwoFinite

set_option autoImplicit false
noncomputable section
namespace CurvedDudeney.Beta
open Set

/-- Endpoints of a matched band are paired using the actual endpoint
equation in the material certificate, never a freely chosen permutation. -/
def endpointFlip {D : Three} {I : Incidence D} {F : Skeleton I}
    {R : SimpleRay F} {G : MaterialGraph D} (M : MaterialCertificate R G)
    (e : Fin G.edgeCount) : Bool := Classical.choose (M.endpointMatch e)

def actualMatchMate {D : Three} {I : Incidence D} {F : Skeleton I}
    {R : SimpleRay F} {G : MaterialGraph D} (M : MaterialCertificate R G)
    (f : EndpointFlag G) : EndpointFlag G :=
  (f.1, !f.2.1, if endpointFlip M f.1 then !f.2.2 else f.2.2)

theorem actualMatchMate_involution {D : Three} {I : Incidence D}
    {F : Skeleton I} {R : SimpleRay F} {G : MaterialGraph D}
    (M : MaterialCertificate R G) : Function.Involutive (actualMatchMate M) := by
  rintro ⟨e,b,d⟩
  cases h : endpointFlip M e <;> cases b <;> cases d <;> simp [actualMatchMate,h]

theorem actualMatchMate_transport {D : Three} {I : Incidence D}
    {F : Skeleton I} {R : SimpleRay F} {G : MaterialGraph D}
    (M : MaterialCertificate R G) (f : EndpointFlag G) (h : f.2.1 = false) :
    G.transport f.1 (flagPoint G f) = flagPoint G (actualMatchMate M f) := by
  rcases f with ⟨e,b,d⟩
  change b = false at h
  subst b
  exact Classical.choose_spec (M.endpointMatch e) d

def matchFlagMap {D : Three} (G : MaterialGraph D) (f : EndpointFlag G) :
    Plane ≃ᵢ Plane :=
  if f.2.1 then (G.transport f.1).symm else G.transport f.1

/-- The transport equation holds also on the reverse side of a band. -/
theorem matchFlag_actual {D : Three} {G : MaterialGraph D}
    (C : EndpointCircuits G) (f : EndpointFlag G) :
    matchFlagMap G f (flagPoint G f) = flagPoint G (C.matchMate f) := by
  cases hs : f.2.1 with
  | false =>
    simp only [matchFlagMap,hs,Bool.false_eq_true,if_false]
    exact C.matchActual f hs
  | true =>
    have hm : (C.matchMate f).2.1 = false := by
      rw [C.matchSide,hs]
      rfl
    have h := C.matchActual (C.matchMate f) hm
    rw [C.matchEdge,C.matchInvolution] at h
    have he := congrArg (fun x => (G.transport f.1).symm x) h
    simpa [matchFlagMap,hs] using he.symm

def flagAdvance {D : Three} {G : MaterialGraph D}
    (C : EndpointCircuits G) (f : EndpointFlag G) : EndpointFlag G :=
  C.matchMate (C.gapMate f)

theorem flagAdvance_injective {D : Three} {G : MaterialGraph D}
    (C : EndpointCircuits G) : Function.Injective (flagAdvance C) :=
  C.matchInvolution.injective.comp C.gapInvolution.injective

def flagHolonomy {D : Three} {G : MaterialGraph D}
    (C : EndpointCircuits G) (f : EndpointFlag G) : ℕ → Plane ≃ᵢ Plane
  | 0 => IsometryEquiv.refl Plane
  | n+1 => (flagHolonomy C f n).trans
      (matchFlagMap G (C.gapMate (walk (flagAdvance C) f n)))

/-- The affine holonomy along the actual finite flag walk transports the
initial endpoint to the endpoint reached by that walk. -/
theorem flagHolonomy_actual {D : Three} {G : MaterialGraph D}
    (C : EndpointCircuits G) (f : EndpointFlag G) (n : ℕ) :
    flagHolonomy C f n (flagPoint G f) = flagPoint G (walk (flagAdvance C) f n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change matchFlagMap G (C.gapMate (walk (flagAdvance C) f n))
      (flagHolonomy C f n (flagPoint G f)) =
        flagPoint G (C.matchMate (C.gapMate (walk (flagAdvance C) f n)))
    rw [ih,← C.gapPoint (walk (flagAdvance C) f n)]
    exact matchFlag_actual C _

theorem walk_cancel_prefix {σ : Type*} (f : σ → σ) (hf : Function.Injective f)
    (s : σ) (i k : ℕ) (h : walk f s i = walk f s (i+k)) :
    s = walk f s k := by
  induction i with
  | zero => simpa [walk] using h
  | succ i ih =>
    apply ih
    apply hf
    simpa only [Nat.succ_add,walk] using h

theorem finite_injective_walk_period {σ : Type*} [Finite σ]
    (f : σ → σ) (hf : Function.Injective f) (s : σ) :
    ∃ k : ℕ, 0 < k ∧ walk f s k = s := by
  obtain ⟨i,j,hne,he⟩ := Finite.exists_ne_map_eq_of_infinite (walk f s)
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · have h : i+(j-i)=j := by omega
    exact ⟨j-i,by omega,(walk_cancel_prefix f hf s i (j-i) (by rw [h]; exact he)).symm⟩
  · have h : j+(i-j)=i := by omega
    exact ⟨i-j,by omega,(walk_cancel_prefix f hf s j (i-j) (by rw [h]; exact he.symm)).symm⟩

/-- Every alternating endpoint walk closes, and its actual affine
holonomy fixes the original endpoint. Fixing one point alone is not a
claim of trivial rotation or of circularity. -/
theorem flag_periodic_holonomy {D : Three} {G : MaterialGraph D}
    (C : EndpointCircuits G) (f : EndpointFlag G) :
    ∃ n : ℕ, 0 < n ∧ walk (flagAdvance C) f n = f ∧
      flagHolonomy C f n (flagPoint G f) = flagPoint G f := by
  obtain ⟨n,hn,he⟩ := finite_injective_walk_period
    (flagAdvance C) (flagAdvance_injective C) f
  exact ⟨n,hn,he,(flagHolonomy_actual C f n).trans (congrArg (flagPoint G) he)⟩

/-- Numeric consequence of the active-triple charge formula, with the
geometric identification of the counts kept as premises. -/
theorem active_triple_count (v e gaps ports paired active full : ℕ)
    (hpos : 0 < gaps) (hdeg : gaps + 2*v = 2*e)
    (hport : 2*ports = 2*paired + active + 2*full + gaps)
    (hinj : gaps ≤ active + 2*full)
    (hactive : active ≤ 3) (hfull : full < active) :
    active = 2 ∧ (gaps = 2 ∨ (gaps = 4 ∧ full = 1)) := by
  omega

theorem rank_from_active_triples (v e gaps ports paired active full : ℕ)
    (hpos : 0 < gaps) (hdeg : gaps + 2*v = 2*e)
    (hport : 2*ports = 2*paired + active + 2*full + gaps)
    (hinj : gaps ≤ active + 2*full)
    (hactive : active ≤ 3) (hfull : full < active)
    (hnoFour : gaps ≠ 4) : e = v + 1 := by
  have h := active_triple_count v e gaps ports paired active full
    hpos hdeg hport hinj hactive hfull
  omega

/-- For the intended mark-cut material construction all internal gaps are
in the open material arcs and therefore unmarked there. The present
CoreGeometry charge fields cannot coexist with these two properties and
the positive internal gap count of CertifiedCore. -/
theorem coreGeometry_conflict_at_mark_cuts {D : Three} {I : Incidence D}
    {F : Skeleton I} {R : SimpleRay F} {C : CertifiedCore R}
    (H : CoreGeometry C)
    (hcut : ∀ v c x, x ∈ arcOpen (C.graph.arc v).arc →
      x ∉ I.marks c (C.graph.arc v).owner)
    (hopen : ∀ f ∈ C.circuits.gapRepresentative,
      C.graph.color f.1 = C.graph.color (C.circuits.gapMate f).1 →
        flagPoint C.graph f ∈ arcOpen (C.graph.arc (flagVertex C.graph f)).arc) :
    False := by
  classical
  have hpos : 0 < C.circuits.internalCount := C.countsMatch ▸ C.counts.positive
  unfold EndpointCircuits.internalCount at hpos
  obtain ⟨f,hf⟩ := Finset.card_pos.mp hpos
  have h := Finset.mem_filter.mp hf
  exact localCharge_conflict H hcut f h.1 h.2 (hopen f h.1 h.2)


/-- The actual adjacent flag: switch colours at a material endpoint,
and use the same colour at an interior partition cut. -/
def GapNeighbor {D : Three} (G : MaterialGraph D)
    (f g : EndpointFlag G) : Prop :=
  g ≠ f ∧ flagVertex G g = flagVertex G f ∧ flagPoint G g = flagPoint G f ∧
    (G.color g.1 = G.color f.1 ↔
      flagPoint G f ∈ arcOpen (G.arc (flagVertex G f)).arc)

theorem gapNeighbor_symm {D : Three} {G : MaterialGraph D}
    {f g : EndpointFlag G} (h : GapNeighbor G f g) : GapNeighbor G g f := by
  obtain ⟨hne,hv,hp,hc⟩ := h
  refine ⟨hne.symm,hv.symm,hp.symm,?_⟩
  rw [hv,hp]
  exact ⟨fun he => hc.mp he.symm,fun he => (hc.mpr he).symm⟩

def gapMateOfUnique {D : Three} {G : MaterialGraph D}
    (H : ∀ f : EndpointFlag G, ∃! g, GapNeighbor G f g)
    (f : EndpointFlag G) : EndpointFlag G := Classical.choose (H f)

theorem gapMateOfUnique_actual {D : Three} {G : MaterialGraph D}
    (H : ∀ f : EndpointFlag G, ∃! g, GapNeighbor G f g)
    (f : EndpointFlag G) : GapNeighbor G f (gapMateOfUnique H f) :=
  (Classical.choose_spec (H f)).1

theorem gapMateOfUnique_involutive {D : Three} {G : MaterialGraph D}
    (H : ∀ f : EndpointFlag G, ∃! g, GapNeighbor G f g) :
    Function.Involutive (gapMateOfUnique H) := by
  intro f
  exact ((Classical.choose_spec (H (gapMateOfUnique H f))).2 f
    (gapNeighbor_symm (gapMateOfUnique_actual H f))).symm

/-- The same actual endpoint match without requiring the other material
certificate fields. -/
def graphEndpointFlip {D : Three} (G : MaterialGraph D) (e : Fin G.edgeCount) : Bool :=
  Classical.choose (endpointMatch_from_graph G e)

def graphMatchMate {D : Three} (G : MaterialGraph D)
    (f : EndpointFlag G) : EndpointFlag G :=
  (f.1,!f.2.1,if graphEndpointFlip G f.1 then !f.2.2 else f.2.2)

theorem graphMatchMate_involutive {D : Three} (G : MaterialGraph D) :
    Function.Involutive (graphMatchMate G) := by
  rintro ⟨e,b,d⟩
  cases he : graphEndpointFlip G e <;> cases b <;> cases d <;>
    simp [graphMatchMate,he]

theorem graphMatchMate_actual {D : Three} (G : MaterialGraph D)
    (f : EndpointFlag G) (h : f.2.1 = false) :
    G.transport f.1 (flagPoint G f) = flagPoint G (graphMatchMate G f) := by
  rcases f with ⟨e,b,d⟩
  change b = false at h
  subst b
  exact Classical.choose_spec (endpointMatch_from_graph G e) d

theorem graphMatchMate_free {D : Three} (G : MaterialGraph D) (f : EndpointFlag G) :
    graphMatchMate G f ≠ f := by
  intro h
  have he := congrArg (fun z : EndpointFlag G => z.2.1) h
  change (!f.2.1) = f.2.1 at he
  cases hf : f.2.1 <;> simp_all

theorem walk_add_steps {σ : Type*} (f : σ → σ) (s : σ) (m n : ℕ) :
    walk f (walk f s m) n = walk f s (m+n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change f (walk f (walk f s m) n) = f (walk f s (m+n))
    exact congrArg f ih

theorem walk_source_injective {σ : Type*} (f : σ → σ) (hf : Function.Injective f)
    (n : ℕ) : Function.Injective (fun s => walk f s n) := by
  induction n with
  | zero => exact fun _ _ h => h
  | succ n ih => exact fun _ _ h => ih (hf h)

/-- The gap involution reverses the two-step walk; this requires no
orientability or ambient surface. -/
theorem gap_reverse_walk {σ : Type*} (g m : σ → σ)
    (hg : Function.Involutive g) (hm : Function.Involutive m)
    (s : σ) (n : ℕ) :
    walk (m ∘ g) (g (walk (m ∘ g) s n)) n = g s := by
  let a := m ∘ g
  have he (x : σ) : a (g (a x)) = g x := by
    change m (g (g (m (g x)))) = g x
    rw [hg,hm]
  induction n with
  | zero => rfl
  | succ n ih =>
    change walk a (g (a (walk a s n))) (n+1) = g s
    calc
      _ = walk a (a (g (a (walk a s n)))) n := (walk_shift a _ n).symm
      _ = walk a (g (walk a s n)) n := congrArg (fun x => walk a x n) (he _)
      _ = _ := ih

/-- A two-step orbit cannot contain its gap mate. For an even number
of steps the midpoint would be gap-fixed; for an odd number it would
be match-fixed. -/
theorem no_gap_on_even_walk {σ : Type*} (g m : σ → σ)
    (hg : Function.Involutive g) (hm : Function.Involutive m)
    (hgf : ∀ x, g x ≠ x) (hmf : ∀ x, m x ≠ x)
    (s : σ) (n : ℕ) : walk (m ∘ g) s n ≠ g s := by
  let a := m ∘ g
  have hi : Function.Injective a := hm.injective.comp hg.injective
  intro he
  change walk a s n = g s at he
  let k := n / 2
  by_cases hp : n % 2 = 0
  · have hk : n = k+k := by dsimp [k]; omega
    have heq : walk a (g (walk a s k)) k = walk a (walk a s k) k := by
      rw [gap_reverse_walk g m hg hm s k,walk_add_steps,← hk,he]
    exact hgf _ (walk_source_injective a hi k heq)
  · have hk : n = k+(k+1) := by dsimp [k]; omega
    have heq : walk a (g (walk a s (k+1))) (k+1) =
        walk a (walk a s k) (k+1) := by
      rw [gap_reverse_walk g m hg hm s (k+1),walk_add_steps,← hk,he]
    have hz := walk_source_injective a hi (k+1) heq
    apply hmf (walk a s (k+1))
    calc
      m (walk a s (k+1)) = a (g (walk a s (k+1))) := by
        change m (walk a s (k+1)) = m (g (g (walk a s (k+1))))
        rw [hg]
      _ = a (walk a s k) := congrArg a hz
      _ = walk a s (k+1) := rfl

/-- Two flags in the same forward two-step orbit, allowing a common
future, form an equivalence relation without any finiteness premise. -/
def commonFutureSetoid {σ : Type*} (a : σ → σ) : Setoid σ where
  r := fun x y => ∃ n m : ℕ, walk a x n = walk a y m
  iseqv := by
    refine ⟨fun x => ⟨0,0,rfl⟩,?_,?_⟩
    · rintro x y ⟨n,m,h⟩
      exact ⟨m,n,h.symm⟩
    · rintro x y z ⟨n,m,h⟩ ⟨p,q,h'⟩
      refine ⟨n+p,q+m,?_⟩
      calc
        walk a x (n+p) = walk a (walk a x n) p := (walk_add_steps a x n p).symm
        _ = walk a (walk a y m) p := congrArg (fun t => walk a t p) h
        _ = walk a y (m+p) := walk_add_steps a y m p
        _ = walk a y (p+m) := by rw [Nat.add_comm m p]
        _ = walk a (walk a y p) m := (walk_add_steps a y p m).symm
        _ = walk a (walk a z q) m := congrArg (fun t => walk a t m) h'
        _ = walk a z (q+m) := walk_add_steps a z q m

theorem commonFuture_gap_distinct {σ : Type*} (g m : σ → σ)
    (hg : Function.Involutive g) (hm : Function.Involutive m)
    (hgf : ∀ x, g x ≠ x) (hmf : ∀ x, m x ≠ x) (s : σ) :
    ¬ (commonFutureSetoid (m ∘ g)).r s (g s) := by
  let a := m ∘ g
  have hi : Function.Injective a := hm.injective.comp hg.injective
  rintro ⟨n,k,h⟩
  change walk a s n = walk a (g s) k at h
  rcases le_total k n with hkn | hnk
  · have he : walk a (walk a s (n-k)) k = walk a (g s) k := by
      rw [walk_add_steps,show n-k+k=n by omega]
      exact h
    exact no_gap_on_even_walk g m hg hm hgf hmf s (n-k)
      (walk_source_injective a hi k he)
  · have he : walk a (walk a (g s) (k-n)) n = walk a s n := by
      rw [walk_add_steps,show k-n+n=k by omega]
      exact h.symm
    have he' := walk_source_injective a hi n he
    exact no_gap_on_even_walk g m hg hm hgf hmf (g s) (k-n) (he'.trans (hg s).symm)

/-- Construct the departure bit from the two involutions themselves.
The two-step orbit quotient gives two different classes at every gap. -/
theorem departure_of_involutions {σ : Type*} [Finite σ] (g m : σ → σ)
    (hg : Function.Involutive g) (hm : Function.Involutive m)
    (hgf : ∀ x, g x ≠ x) (hmf : ∀ x, m x ≠ x) :
    ∃ dep : σ → Bool, (∀ x, dep (g x) = !dep x) ∧
      (∀ x, dep (m x) = !dep x) := by
  classical
  let S := commonFutureSetoid (m ∘ g)
  let Q := Quotient S
  letI : Fintype Q := Fintype.ofFinite Q
  let e : Q ≃ Fin (Fintype.card Q) := Fintype.equivFin Q
  let key : σ → Fin (Fintype.card Q) := fun x => e (Quotient.mk S x)
  have hstep (x : σ) : key ((m ∘ g) x) = key x := by
    apply congrArg e
    apply Quotient.sound
    exact ⟨0,1,rfl⟩
  have hne (x : σ) : key x ≠ key (g x) := by
    intro he
    exact commonFuture_gap_distinct g m hg hm hgf hmf x
      (Quotient.exact (e.injective he))
  let dep : σ → Bool := fun x => decide (key x < key (g x))
  have hgap (x : σ) : dep (g x) = !dep x := by
    change decide (key (g x) < key (g (g x))) = !decide (key x < key (g x))
    rw [hg]
    rcases lt_or_gt_of_ne (hne x) with h | h
    · simp [h,not_lt_of_ge h.le]
    · simp [h,not_lt_of_ge h.le]
  refine ⟨dep,hgap,?_⟩
  intro x
  have h1 : key (m x) = key (g x) := by
    have he := hstep (g x)
    change key (m (g (g x))) = key (g x) at he
    rwa [hg] at he
  have h2 : key (g (m x)) = key x := by
    have he := hstep (g (m x))
    change key (m (g (g (m x)))) = key (g (m x)) at he
    rw [hg,hm] at he
    exact he.symm
  change decide (key (m x) < key (g (m x))) = !decide (key x < key (g x))
  rw [h1,h2]
  have h := hgap x
  change decide (key (g x) < key (g (g x))) = !decide (key x < key (g x)) at h
  rwa [hg] at h

/-- The actual alternating circuit relation, made symmetric by the two
involutions. -/
def alternatingCircuitSetoid {σ : Type*} (g m : σ → σ)
    (hg : Function.Involutive g) (hm : Function.Involutive m) : Setoid σ where
  r := Relation.ReflTransGen (fun x y => y = g x ∨ y = m x)
  iseqv := by
    refine ⟨fun _ => Relation.ReflTransGen.refl,?_,?_⟩
    · intro x y h
      induction h with
      | refl => exact Relation.ReflTransGen.refl
      | tail _ he ih =>
        apply (Relation.ReflTransGen.single ?_).trans ih
        rcases he with he | he
        · exact Or.inl ((congrArg g he).trans (hg _)).symm
        · exact Or.inr ((congrArg m he).trans (hm _)).symm
    · intro x y z h h'
      exact h.trans h'

/-- Given just the unique actual adjacent flags, construct every circuit
field, including representatives and departure bits. No rank or angular
hypothesis is used. -/
def endpointCircuitsOfUniqueGaps {D : Three} (G : MaterialGraph D)
    (H : ∀ f : EndpointFlag G, ∃! g, GapNeighbor G f g) : EndpointCircuits G := by
  classical
  let gap := gapMateOfUnique H
  let mat := graphMatchMate G
  have hg := gapMateOfUnique_involutive H
  have hm := graphMatchMate_involutive G
  have hf (f : EndpointFlag G) : gap f ≠ f := (gapMateOfUnique_actual H f).1
  let S := alternatingCircuitSetoid gap mat hg hm
  let Q := Quotient S
  letI : Fintype Q := Fintype.ofFinite Q
  let eq : Q ≃ Fin (Fintype.card Q) := Fintype.equivFin Q
  let index : EndpointFlag G ≃ Fin (Fintype.card (EndpointFlag G)) :=
    Fintype.equivFin _
  let rep := Finset.univ.filter (fun f : EndpointFlag G => index f < index (gap f))
  let dep := Classical.choose (departure_of_involutions gap mat hg hm hf (graphMatchMate_free G))
  have hd := Classical.choose_spec
    (departure_of_involutions gap mat hg hm hf (graphMatchMate_free G))
  refine
    { gapMate := gap
      matchMate := mat
      gapInvolution := hg
      matchInvolution := hm
      gapFree := hf
      matchEdge := fun _ => rfl
      matchSide := fun _ => rfl
      matchActual := graphMatchMate_actual G
      gapVertex := fun f => (gapMateOfUnique_actual H f).2.1
      gapPoint := fun f => (gapMateOfUnique_actual H f).2.2.1
      gapRepresentative := rep
      gapRepresentativeExact := ?_
      circuitCount := Fintype.card Q
      circuitOf := fun f => eq (Quotient.mk S f)
      circuitSurj := ?_
      circuitExact := ?_
      departure := dep
      departureGap := hd.1
      departureMatch := hd.2 }
  · intro f
    change f ∈ rep ↔ gap f ∉ rep
    simp only [rep,Finset.mem_filter,Finset.mem_univ,true_and]
    have hgg : gap (gap f) = f := hg f
    rw [hgg]
    have hn : index f ≠ index (gap f) := fun he => hf f (index.injective he).symm
    exact ⟨fun h => not_lt_of_ge h.le,fun h => lt_of_le_of_ne (le_of_not_gt h) hn⟩
  · have hs : Function.Surjective (Quotient.mk S) := fun q =>
      Quotient.inductionOn q (fun f => ⟨f,rfl⟩)
    exact eq.surjective.comp hs
  · intro f k
    constructor
    · intro h
      exact Quotient.exact (eq.injective h)
    · intro h
      exact congrArg eq (Quotient.sound h)


end CurvedDudeney.Beta
