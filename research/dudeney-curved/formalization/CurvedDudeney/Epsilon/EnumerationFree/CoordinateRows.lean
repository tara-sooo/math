import CurvedDudeney.EnumerationFree.Coordinates

set_option autoImplicit false
noncomputable section
namespace CurvedDudeney.Epsilon
open EnumerationFree
open scoped BigOperators Matrix Classical

/-- Indicator elimination after any ring homomorphism. This works for the
coefficient field itself and for its inclusion into the real numbers. -/
theorem indicator_dot {X R : Type} [Fintype X] [CommRing R]
    (φ : Zeta.realCyclotomic →+* R) (a : X) (x : X → R) :
    (∑ c : X, φ (indicator c a)*x c)=x a := by
  classical
  have h (c : X) : φ (indicator c a)*x c=if c=a then x c else 0 := by
    by_cases hc : c=a <;> simp [indicator,hc]
  simp_rw [h]
  simp

section Coordinates
variable {D : Three} {I : Incidence D} {F : Skeleton I}
  {W : WholeArcPartition F} {S : SynchronizedIncidence W}
  {E : ExteriorData S} {C : CornerComponents E} {Q : EndpointClasses C}
  {B : StripWords Q} (H : HolonomyData B)

def mappedCoordinateMatrix {R : Type} [CommRing R]
    (A : CoordinateChart H) (φ : Zeta.realCyclotomic →+* R) :
    Matrix (CoordinateRow S.diagram (2*E.m)) (CoordinateColumn S.diagram (2*E.m)) R :=
  fun r c => φ (coordinateMatrix H A r c)

/-- Evaluation of the explicit affine congruence row, with no collision
assumption on physical site tags or artificial coordinates. -/
theorem coordinate_congruence_row {R : Type} [CommRing R]
    (A : CoordinateChart H) (φ : Zeta.realCyclotomic →+* R)
    (x : CoordinateColumn S.diagram (2*E.m) → R)
    (e : Fin S.diagram.edgeCount) (b : Bool) (j : Fin 2) :
    (mappedCoordinateMatrix H A φ *ᵥ x) (.inl (e,b,j)) =
      x (.inl (physicalSite .target e b,j)) -
        (∑ k : Fin 2, φ (A.linear (S.diagram.owner e) j k) *
          x (.inl (physicalSite .source e b,k))) -
        x (.inr (.inl (S.diagram.owner e,j))) := by
  classical
  have hlin :
      (∑ c : CoordinateColumn S.diagram (2*E.m),
        (∑ k : Fin 2, φ (A.linear (S.diagram.owner e) j k) *
          φ (indicator c (.inl (physicalSite .source e b,k)))) * x c) =
        ∑ k : Fin 2, φ (A.linear (S.diagram.owner e) j k) *
          x (.inl (physicalSite .source e b,k)) := by
    simp only [Finset.sum_mul,mul_assoc]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro k _
    rw [← Finset.mul_sum,indicator_dot]
  change (∑ c : CoordinateColumn S.diagram (2*E.m),
    φ (indicator c (.inl (physicalSite .target e b,j)) -
      (∑ k : Fin 2, A.linear (S.diagram.owner e) j k *
        indicator c (.inl (physicalSite .source e b,k))) -
      indicator c (.inr (.inl (S.diagram.owner e,j)))) * x c) = _
  simp only [map_sub,map_sum,map_mul,sub_mul,Finset.sum_sub_distrib,indicator_dot,hlin]

theorem coordinate_exterior_row {R : Type} [CommRing R]
    (A : CoordinateChart H) (φ : Zeta.realCyclotomic →+* R)
    (x : CoordinateColumn S.diagram (2*E.m) → R) (i : Fin (2*E.m)) (j : Fin 2) :
    (mappedCoordinateMatrix H A φ *ᵥ x) (.inr (.inl (i,j))) =
      x (.inl (exteriorSite E (E.next i),j)) -
        x (.inl (exteriorSite E i,j)) -
        φ (A.direction (E.side i) j)*x (.inr (.inr i)) := by
  classical
  have hstep :
      (∑ c : CoordinateColumn S.diagram (2*E.m),
        (φ (A.direction (E.side i) j)*φ (indicator c (.inr (.inr i))))*x c) =
          φ (A.direction (E.side i) j)*x (.inr (.inr i)) := by
    simp only [mul_assoc]
    rw [← Finset.mul_sum,indicator_dot]
  change (∑ c : CoordinateColumn S.diagram (2*E.m),
    φ (indicator c (.inl (exteriorSite E (E.next i),j)) -
      indicator c (.inl (exteriorSite E i,j)) -
      A.direction (E.side i) j * indicator c (.inr (.inr i))) * x c) = _
  simp only [map_sub,map_mul,sub_mul,Finset.sum_sub_distrib,indicator_dot,hstep]

theorem coordinate_tip_row {R : Type} [CommRing R]
    (A : CoordinateChart H) (φ : Zeta.realCyclotomic →+* R)
    (x : CoordinateColumn S.diagram (2*E.m) → R) (r : Fin 7) (j : Fin 2) :
    (mappedCoordinateMatrix H A φ *ᵥ x) (.inr (.inr (r,j))) =
      x (.inl (exteriorSite E (A.tip r),j)) := by
  change (∑ c : CoordinateColumn S.diagram (2*E.m),
    φ (indicator c (.inl (exteriorSite E (A.tip r),j)))*x c)=_
  exact indicator_dot φ _ x

theorem exists_side_head (E : ExteriorData S) (r : Fin 7) :
    ∃ i, (E.sideOrder r).head?=some i := by
  cases h : E.sideOrder r with
  | nil => exact (E.sideNonempty r h).elim
  | cons i is => exact ⟨i,rfl⟩

theorem triangle_coord_mem (i : Fin 3) (j : Fin 2) :
    (if j=0 then (triangleVertex i).1 else (triangleVertex i).2) ∈
      Zeta.realCyclotomic := by
  fin_cases i <;> fin_cases j <;> norm_num [triangleVertex]
  all_goals exact Zeta.sqrt_three_mem_realCyclotomic

/-- Construct the field-valued chart coefficients and actual side-head
indices. The aligned target directions and unit tips are the remaining
geometric coefficient inputs. -/
def chartOfCoefficients (R : RationalMotionCoefficients H)
    (direction targetTipUnit : Fin 7 → Fin 2 → Zeta.realCyclotomic) :
    CoordinateChart H where
  linear := fun i j k => ⟨_,R i j k⟩
  linearExact := fun _ _ _ => rfl
  direction := direction
  tip := fun r => Classical.choose (exists_side_head E r)
  tipExact := fun r => Classical.choose_spec (exists_side_head E r)
  sourceTip := fun r j => if h : r.val<3 then
    ⟨_,triangle_coord_mem ⟨r.val,h⟩ j⟩ else 0
  sourceTipExact := by
    intro r j hr
    simp [hr]
  targetTipUnit := targetTipUnit

/-- The actual vector uses a single variable per physical site. -/
def actualCoordinateVector (shift : Plane) :
    CoordinateColumn S.diagram (2*E.m) → ℝ
  | .inl (.inl i,j) => S.diagram.sitePoint .source i j
  | .inl (.inr i,j) => (H.alignment (S.diagram.sitePoint .target i)-shift) j
  | .inr (.inl (i,j)) => (H.alignment (D.motion i 0)-shift) j
  | .inr (.inr i) => E.length i

/-- Actual affine congruence is proved from the retained physical endpoint
coordinates and the existing affine isometry coordinate identity. -/
theorem actual_congruence_row (A : CoordinateChart H) (shift : Plane)
    (e : Fin S.diagram.edgeCount) (b : Bool) (j : Fin 2) :
    (realMatrix (coordinateMatrix H A) *ᵥ actualCoordinateVector H shift)
      (.inl (e,b,j))=0 := by
  change (mappedCoordinateMatrix H A Zeta.realCyclotomic.subtype *ᵥ
    actualCoordinateVector H shift) (.inl (e,b,j))=0
  rw [coordinate_congruence_row]
  change (H.alignment (S.diagram.sitePoint .target (S.diagram.site .target e b))-shift) j -
    (∑ k : Fin 2, (A.linear (S.diagram.owner e) j k : ℝ) *
      S.diagram.sitePoint .source (S.diagram.site .source e b) k) -
    (H.alignment (D.motion (S.diagram.owner e) 0)-shift) j=0
  simp only [A.linearExact,S.diagram.siteCoordinates,(S.diagram.coordinates e b).1,
    (S.diagram.coordinates e b).2,PiLp.sub_apply,Fin.sum_univ_two]
  have he := Gamma.motion_coordinates ((D.motion (S.diagram.owner e)).trans H.alignment)
    (S.diagram.vertex (S.diagram.endpoint e b)) j
  change H.alignment (D.motion (S.diagram.owner e)
      (S.diagram.vertex (S.diagram.endpoint e b))) j =
    Gamma.motionCoef ((D.motion (S.diagram.owner e)).trans H.alignment) j 0 *
      S.diagram.vertex (S.diagram.endpoint e b) 0 +
    Gamma.motionCoef ((D.motion (S.diagram.owner e)).trans H.alignment) j 1 *
      S.diagram.vertex (S.diagram.endpoint e b) 1 +
    H.alignment (D.motion (S.diagram.owner e) 0) j at he
  linarith only [he]

def chartPoint (shift : Plane) (i : Fin (2*E.m)) (j : Fin 2) : ℝ :=
  if E.onSource i then E.vertex i j else (H.alignment (E.vertex i)-shift) j

theorem actual_exteriorSite (shift : Plane) (i : Fin (2*E.m)) (j : Fin 2) :
    actualCoordinateVector H shift (.inl (exteriorSite E i,j))=chartPoint H shift i j := by
  unfold exteriorSite chartPoint ExteriorData.onSource
  rw [E.vertexStart i]
  cases h : (E.leaf i).val.1 <;>
    simp_all [physicalSite,actualCoordinateVector,S.diagram.siteCoordinates]

/-- All real matrix rows follow from actual side displacement and tip
coordinates; affine rows and shared site identities require no extra input. -/
theorem coordinate_actual_solves (A : CoordinateChart H) (shift : Plane)
    (hstep : ∀ i j, chartPoint H shift (E.next i) j-chartPoint H shift i j =
      (A.direction (E.side i) j : ℝ)*E.length i)
    (htip : ∀ r j, chartPoint H shift (A.tip r) j =
      if r.val<3 then (A.sourceTip r j : ℝ) else equalAreaSide*(A.targetTipUnit r j : ℝ)) :
    realMatrix (coordinateMatrix H A) *ᵥ actualCoordinateVector H shift =
      fun r => (coordinateRhs0 H A r : ℝ)+equalAreaSide*(coordinateRhs1 H A r : ℝ) := by
  funext r
  rcases r with ⟨e,b,j⟩|⟨i,j⟩|⟨r,j⟩
  · simpa [coordinateRhs0,coordinateRhs1] using actual_congruence_row H A shift e b j
  · change (mappedCoordinateMatrix H A Zeta.realCyclotomic.subtype *ᵥ
      actualCoordinateVector H shift) (.inr (.inl (i,j)))=_
    rw [coordinate_exterior_row,actual_exteriorSite,actual_exteriorSite]
    change chartPoint H shift (E.next i) j-chartPoint H shift i j -
      (A.direction (E.side i) j : ℝ)*E.length i=_
    rw [hstep]
    simp [coordinateRhs0,coordinateRhs1]
  · change (mappedCoordinateMatrix H A Zeta.realCyclotomic.subtype *ᵥ
      actualCoordinateVector H shift) (.inr (.inr (r,j)))=_
    rw [coordinate_tip_row,actual_exteriorSite,htip]
    by_cases hr : r.val<3 <;> simp [coordinateRhs0,coordinateRhs1,hr]

/-- A solution of the separated field system is an actual real coordinate
assignment for the separated rows; the field inclusion commutes with the
finite matrix product. -/
theorem separated_coordinate_real (A : CoordinateChart H)
    (x : CoordinateColumn S.diagram (2*E.m) → Zeta.realCyclotomic)
    (hx : coordinateMatrix H A *ᵥ x=coordinateRhs0 H A) :
    realMatrix (coordinateMatrix H A) *ᵥ realVector x=
      realVector (coordinateRhs0 H A) := by
  funext r
  have he := congrArg (fun z : CoordinateRow S.diagram (2*E.m) →
    Zeta.realCyclotomic => (z r : ℝ)) hx
  change (↑(coordinateMatrix H A r ⬝ᵥ x) : ℝ)=(coordinateRhs0 H A r : ℝ) at he
  rw [real_dot] at he
  exact he

theorem separated_affine_row (A : CoordinateChart H)
    (x : CoordinateColumn S.diagram (2*E.m) → Zeta.realCyclotomic)
    (hx : coordinateMatrix H A *ᵥ x=coordinateRhs0 H A)
    (e : Fin S.diagram.edgeCount) (b : Bool) (j : Fin 2) :
    (x (.inl (physicalSite .target e b,j)) : ℝ) =
      (∑ k : Fin 2, (A.linear (S.diagram.owner e) j k : ℝ) *
        (x (.inl (physicalSite .source e b,k)) : ℝ)) +
      (x (.inr (.inl (S.diagram.owner e,j))) : ℝ) := by
  have he := congrFun (separated_coordinate_real H A x hx) (.inl (e,b,j))
  change (mappedCoordinateMatrix H A Zeta.realCyclotomic.subtype *ᵥ realVector x)
    (.inl (e,b,j))=0 at he
  rw [coordinate_congruence_row] at he
  change (x (.inl (physicalSite .target e b,j)) : ℝ) -
    (∑ k : Fin 2, (A.linear (S.diagram.owner e) j k : ℝ) *
      (x (.inl (physicalSite .source e b,k)) : ℝ)) -
    (x (.inr (.inl (S.diagram.owner e,j))) : ℝ)=0 at he
  linarith only [he]

theorem separated_exterior_row (A : CoordinateChart H)
    (x : CoordinateColumn S.diagram (2*E.m) → Zeta.realCyclotomic)
    (hx : coordinateMatrix H A *ᵥ x=coordinateRhs0 H A)
    (i : Fin (2*E.m)) (j : Fin 2) :
    (x (.inl (exteriorSite E (E.next i),j)) : ℝ) -
      (x (.inl (exteriorSite E i,j)) : ℝ) =
      (A.direction (E.side i) j : ℝ)*(x (.inr (.inr i)) : ℝ) := by
  have he := congrFun (separated_coordinate_real H A x hx) (.inr (.inl (i,j)))
  change (mappedCoordinateMatrix H A Zeta.realCyclotomic.subtype *ᵥ realVector x)
    (.inr (.inl (i,j)))=0 at he
  rw [coordinate_exterior_row] at he
  change (x (.inl (exteriorSite E (E.next i),j)) : ℝ) -
    (x (.inl (exteriorSite E i,j)) : ℝ) -
    (A.direction (E.side i) j : ℝ)*(x (.inr (.inr i)) : ℝ)=0 at he
  linarith only [he]

theorem separated_tip_row (A : CoordinateChart H)
    (x : CoordinateColumn S.diagram (2*E.m) → Zeta.realCyclotomic)
    (hx : coordinateMatrix H A *ᵥ x=coordinateRhs0 H A)
    (r : Fin 7) (j : Fin 2) :
    (x (.inl (exteriorSite E (A.tip r),j)) : ℝ) =
      if r.val<3 then (A.sourceTip r j : ℝ) else 0 := by
  have he := congrFun (separated_coordinate_real H A x hx) (.inr (.inr (r,j)))
  change (mappedCoordinateMatrix H A Zeta.realCyclotomic.subtype *ᵥ realVector x)
    (.inr (.inr (r,j)))=(coordinateRhs0 H A (.inr (.inr (r,j))) : ℝ) at he
  rw [coordinate_tip_row] at he
  change (x (.inl (exteriorSite E (A.tip r),j)) : ℝ) =
    (coordinateRhs0 H A (.inr (.inr (r,j))) : ℝ) at he
  by_cases hr : r.val<3
  · rw [if_pos hr]
    rwa [coordinateRhs0,if_pos hr] at he
  · rw [if_neg hr]
    rwa [coordinateRhs0,if_neg hr,Subfield.coe_zero] at he

end Coordinates
end CurvedDudeney.Epsilon
