import CurvedDudeney.EnumerationFree.Endpoint

set_option autoImplicit false
noncomputable section
namespace CurvedDudeney.EnumerationFree
open scoped BigOperators Matrix Classical

/-- Exactly one coordinate variable per physical site and coordinate;
translations are indexed by piece and scalar steps by exterior interval.
Distinct intrinsic endpoints at the same physical site use the same variable. -/
abbrev PhysicalSite {D : Three} (G : RetainedDiagram D) :=
  Fin (G.siteCount .source) ⊕ Fin (G.siteCount .target)

def physicalSite {D : Three} {G : RetainedDiagram D}
    (c : Placement) (e : Fin G.edgeCount) (b : Bool) : PhysicalSite G :=
  match c with
  | .source => .inl (G.site .source e b)
  | .target => .inr (G.site .target e b)

abbrev CoordinateColumn {D : Three} (G : RetainedDiagram D) (n : ℕ) :=
  (PhysicalSite G × Fin 2) ⊕ ((Fin 3 × Fin 2) ⊕ Fin n)

/-- Rows: affine congruence at each intrinsic endpoint, exterior
collinearity on each interval, then the seven actual polygon tips. -/
abbrev CoordinateRow {D : Three} (G : RetainedDiagram D) (n : ℕ) :=
  (Fin G.edgeCount × Bool × Fin 2) ⊕ ((Fin n × Fin 2) ⊕ (Fin 7 × Fin 2))

section System
variable {D : Three} {I : Incidence D} {F : Skeleton I}
  {W : WholeArcPartition F} {S : SynchronizedIncidence W}
  {E : ExteriorData S} {C : CornerComponents E} {Q : EndpointClasses C}
  {B : StripWords Q} (H : HolonomyData B)

def exteriorSite (X : ExteriorData S) (i : Fin (2*X.m)) : PhysicalSite S.diagram :=
  physicalSite (X.leaf i).val.1 (X.leaf i).val.2
    (globalStartBit S (X.leaf i).val)

/-- The field-valued linear parts, directions and anchored tip coordinates
in the actual aligned chart. The two charts have independent origins. -/
structure CoordinateChart where
  linear : Fin 3 → Fin 2 → Fin 2 → Zeta.realCyclotomic
  linearExact : ∀ i j k, (linear i j k : ℝ) =
    Gamma.motionCoef ((D.motion i).trans H.alignment) j k
  direction : Fin 7 → Fin 2 → Zeta.realCyclotomic
  tip : Fin 7 → Fin (2*E.m)
  tipExact : ∀ r, (E.sideOrder r).head?=some (tip r)
  sourceTip : Fin 7 → Fin 2 → Zeta.realCyclotomic
  sourceTipExact : ∀ r j (hr : r.val<3),
    (sourceTip r j : ℝ) = if j=0 then
      (triangleVertex ⟨r.val,hr⟩).1
      else (triangleVertex ⟨r.val,hr⟩).2
  targetTipUnit : Fin 7 → Fin 2 → Zeta.realCyclotomic

def indicator {X : Type} (x y : X) : Zeta.realCyclotomic :=
  if x=y then 1 else 0

/-- The coefficient matrix is explicit and indexed by the actual finite
diagram, not by a list of possible dissections or an arbitrary system. -/
def coordinateMatrix (A : CoordinateChart H) :
    Matrix (CoordinateRow S.diagram (2*E.m))
      (CoordinateColumn S.diagram (2*E.m)) Zeta.realCyclotomic :=
  fun r c =>
    match r with
    | .inl (e,b,j) =>
      indicator c (.inl (physicalSite .target e b,j)) -
      (∑ k : Fin 2, A.linear (S.diagram.owner e) j k *
        indicator c (.inl (physicalSite .source e b,k))) -
      indicator c (.inr (.inl (S.diagram.owner e,j)))
    | .inr (.inl (i,j)) =>
      indicator c (.inl (exteriorSite E (E.next i),j)) -
      indicator c (.inl (exteriorSite E i,j)) -
      A.direction (E.side i) j * indicator c (.inr (.inr i))
    | .inr (.inr (r,j)) =>
      indicator c (.inl (exteriorSite E (A.tip r),j))

def coordinateRhs0 (A : CoordinateChart H) :
    CoordinateRow S.diagram (2*E.m) → Zeta.realCyclotomic
  | .inl _ => 0
  | .inr (.inl _) => 0
  | .inr (.inr (r,j)) => if r.val<3 then A.sourceTip r j else 0

def coordinateRhs1 (A : CoordinateChart H) :
    CoordinateRow S.diagram (2*E.m) → Zeta.realCyclotomic
  | .inl _ => 0
  | .inr (.inl _) => 0
  | .inr (.inr (r,j)) => if r.val<3 then 0 else A.targetTipUnit r j

/-- Actual chart values and proof obligations for encoding/decoding the
displayed matrix. Separated solutions have no positivity or injectivity
requirements. The old abstract matrix lemma remains reusable. -/
structure ActualCoordinateEncoding where
  chart : CoordinateChart H
  shift : Plane
  actual : CoordinateColumn S.diagram (2*E.m) → ℝ
  sourceValue : ∀ i j, actual (.inl (.inl i,j)) =
    S.diagram.sitePoint .source i j
  targetValue : ∀ i j, actual (.inl (.inr i,j)) =
    (H.alignment (S.diagram.sitePoint .target i)-shift) j
  translationValue : ∀ i j, actual (.inr (.inl (i,j))) =
    (H.alignment (D.motion i 0)-shift) j
  stepValue : ∀ i, actual (.inr (.inr i)) = E.length i
  actualSolves : realMatrix (coordinateMatrix H chart) *ᵥ actual =
    fun i => (coordinateRhs0 H chart i : ℝ) +
      equalAreaSide*(coordinateRhs1 H chart i : ℝ)
  decode : ∀ x : CoordinateColumn S.diagram (2*E.m) → Zeta.realCyclotomic,
    coordinateMatrix H chart *ᵥ x=coordinateRhs0 H chart → FirstAreaWitness

theorem first_area_from_actual_system (A : ActualCoordinateEncoding H) : False := by
  obtain ⟨⟨x,hx⟩,_⟩ := separate_finite_system Zeta.realCyclotomic
    equalAreaSide scale_not_realCyclotomic (coordinateMatrix H A.chart)
      (coordinateRhs0 H A.chart) (coordinateRhs1 H A.chart) A.actual A.actualSolves
  exact first_area_impossible (A.decode x hx)

end System
end CurvedDudeney.EnumerationFree
