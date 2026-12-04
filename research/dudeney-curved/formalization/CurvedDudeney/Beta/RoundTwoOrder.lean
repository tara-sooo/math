import CurvedDudeney.Beta.RoundTwoImpl

set_option autoImplicit false
noncomputable section
namespace CurvedDudeney.Beta
open Set
open scoped BigOperators

/-- Every actual compact arc is homeomorphic to its parameter interval. -/
def arcChart (a : Arc) : ArcParameter ≃ₜ a.carrier := by
  let f : ArcParameter → a.carrier := fun t => ⟨a.point t,⟨t,rfl⟩⟩
  let e : ArcParameter ≃ a.carrier := Equiv.ofBijective f
    ⟨fun x y h => a.injective (congrArg Subtype.val h),
      fun x => by obtain ⟨t,ht⟩ := x.property; exact ⟨t,Subtype.ext ht⟩⟩
  exact Continuous.homeoOfEquivCompactToT2 (f := e) (a.continuous.subtype_mk _)

theorem arcChart_apply (a : Arc) (t : ArcParameter) :
    (arcChart a t).val = a.point t := rfl

def parameterMap (a : Arc) (f : ArcParameter → Plane)
    (h : Set.range f ⊆ a.carrier) : ArcParameter → ArcParameter :=
  fun t => (arcChart a).symm ⟨f t,h ⟨t,rfl⟩⟩

theorem parameterMap_actual (a : Arc) (f : ArcParameter → Plane)
    (h : Set.range f ⊆ a.carrier) (t : ArcParameter) :
    a.point (parameterMap a f h t) = f t := by
  exact congrArg Subtype.val ((arcChart a).apply_symm_apply ⟨f t,h ⟨t,rfl⟩⟩)

theorem parameterMap_continuous (a : Arc) (f : ArcParameter → Plane)
    (h : Set.range f ⊆ a.carrier) (hf : Continuous f) :
    Continuous (parameterMap a f h) :=
  (arcChart a).symm.continuous.comp (hf.subtype_mk _)

theorem parameterMap_injective (a : Arc) (f : ArcParameter → Plane)
    (h : Set.range f ⊆ a.carrier) (hf : Function.Injective f) :
    Function.Injective (parameterMap a f h) := by
  intro x y he
  apply hf
  rw [← parameterMap_actual a f h x, ← parameterMap_actual a f h y, he]

theorem parameter_order (f : ArcParameter → ArcParameter) (hc : Continuous f)
    (hi : Function.Injective f) : StrictMono f ∨ StrictAnti f := by
  have h := Continuous.strictMono_of_inj_boundedOrder'
    (continuous_subtype_val.comp hc)
    (Subtype.val_injective.comp hi)
  exact h

/-- Construct the actual ordered interval of an attachment. The range is
obtained from the material certificate, not chosen independently. -/
def orderedAttachment_of_material {D : Three} {I : Incidence D} {F : Skeleton I}
    {R : SimpleRay F} {G : MaterialGraph D} (M : MaterialCertificate R G)
    (e : Fin G.edgeCount) (b : Bool) : OrderedAttachment D G e b := by
  let a := (G.arc (G.endpoint e b)).arc
  let f := (G.attachment e b).point
  let h : Set.range f ⊆ a.carrier := G.attachmentContained e b
  let g := parameterMap a f h
  let l := Classical.choose (M.attachmentInterval e b)
  let r := Classical.choose (Classical.choose_spec (M.attachmentInterval e b))
  have hlr := Classical.choose_spec (Classical.choose_spec (M.attachmentInterval e b))
  refine ⟨l,r,hlr.1,g,?_,parameterMap_continuous a f h (G.attachment e b).continuous,
    parameter_order g (parameterMap_continuous a f h (G.attachment e b).continuous)
      (parameterMap_injective a f h (G.attachment e b).injective),
    fun t => (parameterMap_actual a f h t).symm⟩
  ext x
  constructor
  · rintro ⟨t,rfl⟩
    have hm : f t ∈ (G.attachment e b).carrier := ⟨t,rfl⟩
    rw [hlr.2] at hm
    obtain ⟨y,hy,he⟩ := hm
    have hxy : y = g t := a.injective (he.trans (parameterMap_actual a f h t).symm)
    exact hxy ▸ hy
  · intro hx
    have hm : a.point x ∈ (G.attachment e b).carrier := by
      rw [hlr.2]
      exact ⟨x,hx,rfl⟩
    obtain ⟨t,ht⟩ := hm
    exact ⟨t,a.injective ((parameterMap_actual a f h t).trans ht)⟩

def matchedParameter {D : Three} (G : MaterialGraph D) (e : Fin G.edgeCount) :
    ArcParameter → ArcParameter :=
  parameterMap (G.attachment e true)
    (fun t => G.transport e ((G.attachment e false).point t))
    (by rintro x ⟨t,rfl⟩; exact transport_mem G e ⟨t,rfl⟩)

theorem matchedParameter_actual {D : Three} (G : MaterialGraph D)
    (e : Fin G.edgeCount) (t : ArcParameter) :
    (G.attachment e true).point (matchedParameter G e t) =
      G.transport e ((G.attachment e false).point t) :=
  parameterMap_actual _ _ _ _

theorem matchedParameter_continuous {D : Three} (G : MaterialGraph D)
    (e : Fin G.edgeCount) : Continuous (matchedParameter G e) :=
  parameterMap_continuous _ _ _ ((G.transport e).isometry.continuous.comp
    (G.attachment e false).continuous)

theorem matchedParameter_injective {D : Three} (G : MaterialGraph D)
    (e : Fin G.edgeCount) : Function.Injective (matchedParameter G e) :=
  parameterMap_injective _ _ _ ((G.transport e).injective.comp (G.attachment e false).injective)

theorem orderedCoordinate_injective {D : Three} {G : MaterialGraph D}
    {e : Fin G.edgeCount} {b : Bool} (O : OrderedAttachment D G e b) :
    Function.Injective O.coordinate := by
  intro s t h
  apply (G.attachment e b).injective
  rw [O.actual s,O.actual t,h]

/-- Actual match order in material coordinates (independent of arbitrary
attachment parametrization). This is the matchOrdered field's exact type. -/
def MatchOrder {D : Three} {G : MaterialGraph D}
    (O : ∀ e b, OrderedAttachment D G e b) (e : Fin G.edgeCount) (sgn : Bool) : Prop :=
  ∀ t u,
    G.transport e ((G.attachment e false).point t) = (G.attachment e true).point u →
    ∀ t' u', G.transport e ((G.attachment e false).point t') = (G.attachment e true).point u' →
      (if sgn then ((O e false).coordinate t < (O e false).coordinate t' ↔
        (O e true).coordinate u < (O e true).coordinate u')
       else ((O e false).coordinate t < (O e false).coordinate t' ↔
        (O e true).coordinate u' < (O e true).coordinate u))

theorem exists_matchOrder {D : Three} {G : MaterialGraph D}
    (O : ∀ e b, OrderedAttachment D G e b) (e : Fin G.edgeCount) :
    ∃ sgn, MatchOrder O e sgn := by
  let f := (O e false).coordinate
  let g := fun t => (O e true).coordinate (matchedParameter G e t)
  have hg : StrictMono g ∨ StrictAnti g :=
    parameter_order g ((O e true).continuous.comp (matchedParameter_continuous G e))
      ((orderedCoordinate_injective (O e true)).comp (matchedParameter_injective G e))
  have hpar (t u : ArcParameter)
      (h : G.transport e ((G.attachment e false).point t) = (G.attachment e true).point u) :
      matchedParameter G e t = u :=
    (G.attachment e true).injective ((matchedParameter_actual G e t).trans h)
  rcases (O e false).order with hf | hf <;> rcases hg with hg | hg
  · refine ⟨true,?_⟩
    intro t u ht t' u' ht'
    simp only [if_true]
    rw [← hpar t u ht,← hpar t' u' ht']
    exact hf.lt_iff_lt.trans hg.lt_iff_lt.symm
  · refine ⟨false,?_⟩
    intro t u ht t' u' ht'
    simp only [Bool.false_eq_true, if_false]
    rw [← hpar t u ht,← hpar t' u' ht']
    exact hf.lt_iff_lt.trans hg.lt_iff_gt.symm
  · refine ⟨false,?_⟩
    intro t u ht t' u' ht'
    simp only [Bool.false_eq_true, if_false]
    rw [← hpar t u ht,← hpar t' u' ht']
    exact hf.lt_iff_gt.trans hg.lt_iff_lt.symm
  · refine ⟨true,?_⟩
    intro t u ht t' u' ht'
    simp only [if_true]
    rw [← hpar t u ht,← hpar t' u' ht']
    exact hf.lt_iff_gt.trans hg.lt_iff_gt.symm

/-- No geometric premise beyond MaterialCertificate is needed for the
ordered and matchOrdered fields. Orientation compatibility with the
actual determinant is a separate theorem. -/
theorem material_order_fields {D : Three} {I : Incidence D} {F : Skeleton I}
    {R : SimpleRay F} {G : MaterialGraph D} (M : MaterialCertificate R G) :
    ∃ (O : ∀ e b, OrderedAttachment D G e b) (sgn : Fin G.edgeCount → Bool),
      ∀ e, MatchOrder O e (sgn e) := by
  let O := orderedAttachment_of_material M
  exact ⟨O,fun e => Classical.choose (exists_matchOrder O e),
    fun e => Classical.choose_spec (exists_matchOrder O e)⟩

/-- Actual points at the ends of an attachment. -/
theorem arcEnd_mem (a : Arc) (b : Bool) : arcEnd a b ∈ a.carrier := by
  cases b
  · exact ⟨⟨0,by constructor <;> norm_num⟩,rfl⟩
  · exact ⟨⟨1,by constructor <;> norm_num⟩,rfl⟩

theorem arcEnd_injective (a : Arc) : Function.Injective (arcEnd a) := by
  intro b d h
  cases b <;> cases d
  · rfl
  · exact (Alpha.arc_start_ne_finish a h).elim
  · exact (Alpha.arc_start_ne_finish a h.symm).elim
  · rfl

def flagIntrinsic {D : Three} (G : MaterialGraph D) (f : EndpointFlag G) :
    IntrinsicPoint D :=
  attachmentPoint G f.1 f.2.1 (flagPoint G f) (arcEnd_mem _ _)

theorem gapAdjacent_actual {D : Three} {G : MaterialGraph D}
    (C : EndpointCircuits G) (f : EndpointFlag G) :
    flagPoint G f = flagPoint G (C.gapMate f) ∧
      flagVertex G f = flagVertex G (C.gapMate f) ∧
      ((G.color f.1 ≠ G.color (C.gapMate f).1) ∨
        (f.1,f.2.1) ≠ ((C.gapMate f).1,(C.gapMate f).2.1)) := by
  refine ⟨(C.gapPoint f).symm,(C.gapVertex f).symm,Or.inr ?_⟩
  intro h
  have h1 := congrArg (fun k : Fin G.edgeCount × Bool => k.1) h
  have h2 := congrArg (fun k : Fin G.edgeCount × Bool => k.2) h
  change f.1 = (C.gapMate f).1 at h1
  change f.2.1 = (C.gapMate f).2.1 at h2
  have h3 : f.2.2 = (C.gapMate f).2.2 := by
    apply arcEnd_injective (G.attachment f.1 f.2.1)
    have hp := C.gapPoint f
    unfold flagPoint at hp
    rw [← h1,← h2] at hp
    exact hp.symm
  exact C.gapFree f (Prod.ext h1.symm (Prod.ext h2.symm h3.symm))

/-- This is the exact occurrence demanded by the current gapChargeActual
field. It is defined without any assertion that the occurrence is marked. -/
def localGapCharge {D : Three} (G : MaterialGraph D) (f : EndpointFlag G) :
    Placement × IntrinsicPoint D :=
  (G.color f.1,flagIntrinsic G f)

theorem localGapCharge_actual {D : Three} (G : MaterialGraph D) (f : EndpointFlag G) :
    (localGapCharge G f).1 = G.color f.1 ∧
      (localGapCharge G f).2.owner = (G.arc (flagVertex G f)).owner ∧
      (localGapCharge G f).2.point = flagPoint G f :=
  ⟨rfl,rfl,rfl⟩

/-- The R2 charge is instead the opposite-colour mark on the transported
partner occurrence, not a mark at the internal gap itself. -/
def transportedGapCharge {D : Three} {G : MaterialGraph D}
    (C : EndpointCircuits G) (f : EndpointFlag G) :
    Placement × IntrinsicPoint D :=
  ((G.color f.1).other,flagIntrinsic G (C.matchMate f))

theorem transportedGapCharge_color {D : Three} {G : MaterialGraph D}
    (C : EndpointCircuits G) (f : EndpointFlag G) :
    (transportedGapCharge C f).1 ≠ (localGapCharge G f).1 := by
  change (G.color f.1).other ≠ G.color f.1
  cases G.color f.1 <;> decide

/-- A material vertex cut at every original mark cannot have a same-colour
marked internal gap in its open arc. This identifies the incompatibility
in the present charge contract, without changing it. -/
theorem localCharge_conflict {D : Three} {I : Incidence D} {F : Skeleton I}
    {R : SimpleRay F} {C : CertifiedCore R} (H : CoreGeometry C)
    (hcut : ∀ v c x, x ∈ arcOpen (C.graph.arc v).arc →
      x ∉ I.marks c (C.graph.arc v).owner)
    (f : EndpointFlag C.graph) (hf : f ∈ C.circuits.gapRepresentative)
    (hc : C.graph.color f.1 = C.graph.color (C.circuits.gapMate f).1)
    (hopen : flagPoint C.graph f ∈ arcOpen (C.graph.arc (flagVertex C.graph f)).arc) :
    False := by
  obtain ⟨hcolor,howner,hpoint⟩ := H.gapChargeActual f hf hc
  have hm := H.gapChargeMarked f hf hc
  rw [hcolor,howner,hpoint] at hm
  exact hcut _ _ _ hopen hm


/-- Endpoints of the common parameter interval. -/
def parameterZero : ArcParameter := ⟨0,by constructor <;> norm_num⟩

def parameterOne : ArcParameter := ⟨1,by constructor <;> norm_num⟩

theorem parameterZero_le (t : ArcParameter) : parameterZero ≤ t := t.property.1

theorem parameter_le_one (t : ArcParameter) : t ≤ parameterOne := t.property.2

theorem parameterZero_lt_one : parameterZero < parameterOne := by
  change (0 : ℝ) < 1
  norm_num

/-- The image of an injective continuous coordinate on a compact interval
is precisely the interval between its endpoint values. -/
theorem parameter_range_interval (f : ArcParameter → ArcParameter)
    (hc : Continuous f) (hi : Function.Injective f) :
    ∃ l r : ArcParameter, l < r ∧ Set.range f = Set.Icc l r := by
  letI : PreconnectedSpace ArcParameter :=
    Subtype.preconnectedSpace (isPreconnected_Icc : IsPreconnected (Set.Icc (0 : ℝ) 1))
  have hfill (s t x : ArcParameter) (hx : f s ≤ x ∧ x ≤ f t) : x ∈ Set.range f := by
    have hr : (x : ℝ) ∈ Set.range (fun y : ArcParameter => (f y : ℝ)) :=
      intermediate_value_univ s t (continuous_subtype_val.comp hc) hx
    obtain ⟨y,hy⟩ := hr
    exact ⟨y,Subtype.ext hy⟩
  rcases parameter_order f hc hi with hm | hm
  · refine ⟨f parameterZero,f parameterOne,hm parameterZero_lt_one,?_⟩
    ext x
    constructor
    · rintro ⟨t,rfl⟩
      exact ⟨hm.monotone (parameterZero_le t),hm.monotone (parameter_le_one t)⟩
    · exact hfill parameterZero parameterOne x
  · refine ⟨f parameterOne,f parameterZero,hm parameterZero_lt_one,?_⟩
    ext x
    constructor
    · rintro ⟨t,rfl⟩
      exact ⟨hm.antitone (parameter_le_one t),hm.antitone (parameterZero_le t)⟩
    · exact hfill parameterOne parameterZero x

/-- Attachment interval data follow from actual carrier containment alone;
the interval field of MaterialCertificate is not an extra input. -/
theorem attachment_interval_from_graph {D : Three} (G : MaterialGraph D)
    (e : Fin G.edgeCount) (b : Bool) :
    ∃ l r : ArcParameter, l < r ∧
      (G.attachment e b).carrier =
      (G.arc (G.endpoint e b)).arc.point '' {t | l ≤ t ∧ t ≤ r} := by
  let a := (G.arc (G.endpoint e b)).arc
  let f := (G.attachment e b).point
  let h : Set.range f ⊆ a.carrier := G.attachmentContained e b
  let g := parameterMap a f h
  obtain ⟨l,r,hlr,hrange⟩ := parameter_range_interval g
    (parameterMap_continuous a f h (G.attachment e b).continuous)
    (parameterMap_injective a f h (G.attachment e b).injective)
  refine ⟨l,r,hlr,?_⟩
  change Set.range f = a.point '' Set.Icc l r
  rw [← hrange,← Set.range_comp]
  congr 1
  funext t
  exact (parameterMap_actual a f h t).symm

theorem matchedParameter_surjective {D : Three} (G : MaterialGraph D)
    (e : Fin G.edgeCount) : Function.Surjective (matchedParameter G e) := by
  intro u
  have hu : (G.attachment e true).point u ∈ (G.attachment e true).carrier := ⟨u,rfl⟩
  rw [← G.wholeMatch e] at hu
  obtain ⟨x,⟨t,rfl⟩,ht⟩ := hu
  exact ⟨t,(G.attachment e true).injective ((matchedParameter_actual G e t).trans ht)⟩

/-- Monotone surjections of a unit interval necessarily preserve its two
endpoints; antitone ones swap them. -/
theorem parameter_endpoints_of_surjective (f : ArcParameter → ArcParameter)
    (hs : Function.Surjective f) (ho : StrictMono f ∨ StrictAnti f) :
    (f parameterZero = parameterZero ∧ f parameterOne = parameterOne) ∨
    (f parameterZero = parameterOne ∧ f parameterOne = parameterZero) := by
  obtain ⟨s,hs0⟩ := hs parameterZero
  obtain ⟨t,ht1⟩ := hs parameterOne
  rcases ho with hm | hm
  · left
    constructor
    · apply le_antisymm _ (parameterZero_le _)
      exact (hm.monotone (parameterZero_le s)).trans_eq hs0
    · apply le_antisymm (parameter_le_one _) _
      exact ht1.symm.trans_le (hm.monotone (parameter_le_one t))
  · right
    constructor
    · apply le_antisymm (parameter_le_one _) _
      exact ht1.symm.trans_le (hm.antitone (parameterZero_le t))
    · apply le_antisymm _ (parameterZero_le _)
      exact (hm.antitone (parameter_le_one s)).trans_eq hs0

/-- Endpoint matching is forced by wholeMatch and the actual isometry,
without a MaterialCertificate or a boundary-orientation axiom. -/
theorem endpointMatch_from_graph {D : Three} (G : MaterialGraph D)
    (e : Fin G.edgeCount) :
    ∃ flip : Bool, ∀ b,
      G.transport e (arcEnd (G.attachment e false) b) =
        arcEnd (G.attachment e true) (if flip then !b else b) := by
  let f := matchedParameter G e
  have ho := parameter_order f (matchedParameter_continuous G e)
    (matchedParameter_injective G e)
  rcases parameter_endpoints_of_surjective f (matchedParameter_surjective G e) ho with h | h
  · refine ⟨false,?_⟩
    intro b
    cases b
    · have he := (matchedParameter_actual G e parameterZero).symm
      change _ = (G.attachment e true).point (f parameterZero) at he
      rw [h.1] at he
      exact he
    · have he := (matchedParameter_actual G e parameterOne).symm
      change _ = (G.attachment e true).point (f parameterOne) at he
      rw [h.2] at he
      exact he
  · refine ⟨true,?_⟩
    intro b
    cases b
    · have he := (matchedParameter_actual G e parameterZero).symm
      change _ = (G.attachment e true).point (f parameterZero) at he
      rw [h.1] at he
      exact he
    · have he := (matchedParameter_actual G e parameterOne).symm
      change _ = (G.attachment e true).point (f parameterOne) at he
      rw [h.2] at he
      exact he


end CurvedDudeney.Beta
