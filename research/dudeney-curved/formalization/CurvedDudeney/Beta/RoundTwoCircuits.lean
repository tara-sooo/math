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
    have hm : (C.matchMate f).2.1 = false := by rw [C.matchSide,hs]; rfl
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

end CurvedDudeney.Beta
