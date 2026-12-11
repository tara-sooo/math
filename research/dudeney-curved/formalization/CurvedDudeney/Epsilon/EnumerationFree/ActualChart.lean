import CurvedDudeney.Epsilon.EnumerationFree.ActualTangents

set_option autoImplicit false
noncomputable section
namespace CurvedDudeney.Epsilon
open EnumerationFree
open scoped BigOperators Matrix Classical

def squareDirection (i : Fin 4) : Vec2 :=
  fun j => if i=0 then (if j=0 then -1 else 0)
    else if i=1 then (if j=0 then 0 else -1)
    else if i=2 then (if j=0 then 1 else 0)
    else (if j=0 then 0 else 1)

def squareUnitTip (i : Fin 4) : Vec2 :=
  fun j => if i=0 then (if j=0 then 1 else 0)
    else if i=1 then 1
    else if i=2 then (if j=0 then 0 else 1)
    else 0

def physicalDirection (r : Fin 7) : Vec2 :=
  if h : r.val<3 then triangleDirection ⟨r.val,h⟩
  else squareDirection ⟨r.val-3,by omega⟩

def physicalTip (r : Fin 7) : Vec2 :=
  if h : r.val<3 then
    fun j => if j=0 then (triangleVertex ⟨r.val,h⟩).1 else (triangleVertex ⟨r.val,h⟩).2
  else equalAreaSide • squareUnitTip ⟨r.val-3,by omega⟩

theorem triangleDirection_mem (i : Fin 3) (j : Fin 2) :
    triangleDirection i j ∈ Zeta.realCyclotomic := by
  have h2 : (2 : ℝ) ∈ Zeta.realCyclotomic := by
    rw [← one_add_one_eq_two]
    exact Zeta.realCyclotomic.add_mem Zeta.realCyclotomic.one_mem Zeta.realCyclotomic.one_mem
  have hpos := Zeta.realCyclotomic.div_mem Zeta.realCyclotomic.one_mem h2
  have hhalf := Zeta.realCyclotomic.div_mem
    (Zeta.realCyclotomic.neg_mem Zeta.realCyclotomic.one_mem) h2
  have hs := Zeta.realCyclotomic.div_mem Zeta.sqrt_three_mem_realCyclotomic h2
  have hn := Zeta.realCyclotomic.div_mem
    (Zeta.realCyclotomic.neg_mem Zeta.sqrt_three_mem_realCyclotomic) h2
  fin_cases i <;> fin_cases j <;> norm_num [triangleDirection]
  all_goals first | exact hpos | exact hhalf | exact hs | exact hn

theorem squareDirection_mem (i : Fin 4) (j : Fin 2) :
    squareDirection i j∈Zeta.realCyclotomic := by
  fin_cases i <;> fin_cases j <;> simp [squareDirection]

theorem squareUnitTip_mem (i : Fin 4) (j : Fin 2) :
    squareUnitTip i j∈Zeta.realCyclotomic := by
  fin_cases i <;> fin_cases j <;> simp [squareUnitTip]

/-- Orthogonality and determinant sign recover the other column from one
known column. This needs neither rational-angle enumeration nor a choice
of an arbitrary real-linear projection. -/
theorem motionCoefficients_of_column (f : Plane ≃ᵢ Plane) (k : Fin 2)
    (h : ∀ j, Gamma.motionCoef f j k∈Zeta.realCyclotomic) :
    ∀ i j, Gamma.motionCoef f i j∈Zeta.realCyclotomic := by
  let a := Gamma.motionCoef f 0 0
  let b := Gamma.motionCoef f 0 1
  let c := Gamma.motionCoef f 1 0
  let d := Gamma.motionCoef f 1 1
  let s := motionDet f
  obtain ⟨ha,hb,hz⟩ := Gamma.motion_orthogonal f
  have hdet := Gamma.motionDet_coef f
  change a^2+c^2=1 at ha
  change b^2+d^2=1 at hb
  change a*b+c*d=0 at hz
  change s=a*d-b*c at hdet
  have hd' : d=s*a := calc
    d = (a^2+c^2)*d := by rw [ha,one_mul]
    _ = a*(a*d-b*c)+c*(a*b+c*d) := by ring
    _ = s*a := by rw [← hdet,hz]; ring
  have hb' : b= -(s*c) := calc
    b = (a^2+c^2)*b := by rw [ha,one_mul]
    _ = a*(a*b+c*d)-c*(a*d-b*c) := by ring
    _ = -(s*c) := by rw [← hdet,hz]; ring
  have ha' : a=s*d := calc
    a = (b^2+d^2)*a := by rw [hb,one_mul]
    _ = b*(a*b+c*d)+d*(a*d-b*c) := by ring
    _ = s*d := by rw [hz,← hdet]; ring
  have hc' : c= -(s*b) := calc
    c = (b^2+d^2)*c := by rw [hb,one_mul]
    _ = d*(a*b+c*d)-b*(a*d-b*c) := by ring
    _ = -(s*b) := by rw [hz,← hdet]; ring
  have hs : s∈Zeta.realCyclotomic := by
    rcases Gamma.motionDet_sign f with he|he
    · change motionDet f∈Zeta.realCyclotomic
      rw [he]
      exact Zeta.realCyclotomic.one_mem
    · change motionDet f∈Zeta.realCyclotomic
      rw [he]
      exact Zeta.realCyclotomic.neg_mem Zeta.realCyclotomic.one_mem
  have hAll : a∈Zeta.realCyclotomic ∧ b∈Zeta.realCyclotomic ∧
      c∈Zeta.realCyclotomic ∧ d∈Zeta.realCyclotomic := by
    fin_cases k
    · have hA : a∈Zeta.realCyclotomic := h 0
      have hC : c∈Zeta.realCyclotomic := h 1
      have hB : b ∈ Zeta.realCyclotomic := by
        rw [hb']
        exact Zeta.realCyclotomic.neg_mem (Zeta.realCyclotomic.mul_mem hs hC)
      have hD : d ∈ Zeta.realCyclotomic := by rw [hd']; exact Zeta.realCyclotomic.mul_mem hs hA
      exact ⟨hA, hB, hC, hD⟩
    · have hB : b∈Zeta.realCyclotomic := h 0
      have hD : d∈Zeta.realCyclotomic := h 1
      have hA : a ∈ Zeta.realCyclotomic := by rw [ha']; exact Zeta.realCyclotomic.mul_mem hs hD
      have hC : c ∈ Zeta.realCyclotomic := by
        rw [hc']
        exact Zeta.realCyclotomic.neg_mem (Zeta.realCyclotomic.mul_mem hs hB)
      exact ⟨hA, hB, hC, hD⟩
  intro i j
  fin_cases i <;> fin_cases j
  · exact hAll.1
  · exact hAll.2.1
  · exact hAll.2.2.1
  · exact hAll.2.2.2

section Chart
variable {D : Three} {I : Incidence D} {F : Skeleton I}
  {W : WholeArcPartition F} {S : SynchronizedIncidence W}
  {E : ExteriorData S} {C : CornerComponents E} {Q : EndpointClasses C}
  {B : StripWords Q} (H : HolonomyData B)

/-- The remaining geometric input is in the original fixed polygon
coordinates: actual interval displacements and actual seven tips.
It is shared by both obstructions, not a field-valued chart assumption. -/
structure RawExteriorGeometry (paths : ExteriorSidePaths E) where
  step : ∀ i, planeVector (E.vertex (E.next i))-planeVector (E.vertex i)=
    E.length i • physicalDirection (E.side i)
  tip : ∀ r, planeVector (E.vertex (paths.head r))=physicalTip r

def alignedDirection (r : Fin 7) : Vec2 :=
  if r.val<3 then physicalDirection r
  else (Delta.motionUnit H.alignment).val *ᵥ physicalDirection r

def alignedUnitTip (r : Fin 7) : Vec2 :=
  if h : r.val<3 then 0
  else (Delta.motionUnit H.alignment).val *ᵥ squareUnitTip ⟨r.val-3,by omega⟩

def directedTangentsOfGeometry (paths : ExteriorSidePaths E)
    (G : RawExteriorGeometry paths) : DirectedTangents H where
  direction := alignedDirection H
  sourceExact := by
    intro i
    simp [alignedDirection,physicalDirection,sourceRow,i.isLt]
  displacement := by
    intro i
    by_cases hi : E.onSource i
    · have hs := (onSource_iff_side E i).1 hi
      simpa [alignedVertex,onSource_next,hi,alignedDirection,hs] using G.step i
    · have hs : ¬ (E.side i).val<3 := fun h => hi ((onSource_iff_side E i).2 h)
      have he := motionUnit_difference H.alignment (E.vertex i) (E.vertex (E.next i))
      rw [G.step,mulVec_real_smul] at he
      simpa [alignedVertex,onSource_next,hi,alignedDirection,hs] using he.symm

/-- The chosen cross return is the identity in the aligned coordinates.
Its two actual endpoints therefore identify one target unit direction
with a signed source unit direction. -/
theorem alignment_cross_direction (paths : ExteriorSidePaths E)
    (G : RawExteriorGeometry paths) :
    let i := H.alignIndex
    let j := E.mate i
    (Delta.motionUnit H.alignment).val *ᵥ physicalDirection (E.side j)=
      if E.reverseEnds i then -physicalDirection (E.side i) else physicalDirection (E.side i) := by
  let i := H.alignIndex
  let j := E.mate i
  change _=if E.reverseEnds i then -physicalDirection (E.side i) else physicalDirection (E.side i)
  let f := pathMotion (syncPath S (E.leaf i)) (syncPath S (E.leaf i)).length
  have hEndpoint (b : Bool) :
      H.alignment (E.vertex (if b != E.reverseEnds i then E.next j else j)) =
        E.vertex (if b then E.next i else i) := by
    have h := E.transportEndpoints i b
    change f (E.vertex (if b then E.next i else i)) = _ at h
    have hf : H.alignment = f.symm := H.alignmentExact
    rw [hf]
    exact (congrArg (fun x => f.symm x) h).symm.trans (f.symm_apply_apply _)
  have he := motionUnit_difference H.alignment (E.vertex j) (E.vertex (E.next j))
  rw [G.step, E.mateLength, mulVec_real_smul] at he
  cases hr : E.reverseEnds i
  · have hp : H.alignment (E.vertex j) = E.vertex i := by
      simpa [hr] using hEndpoint false
    have hq : H.alignment (E.vertex (E.next j)) = E.vertex (E.next i) := by
      simpa [hr] using hEndpoint true
    rw [hp, hq, G.step] at he
    funext k
    have hk := congrFun he k
    change E.length i * _ = E.length i * _ at hk
    exact mul_left_cancel₀ (ne_of_gt (E.positive i)) hk
  · have hp : H.alignment (E.vertex j) = E.vertex (E.next i) := by
      simpa [hr] using hEndpoint true
    have hq : H.alignment (E.vertex (E.next j)) = E.vertex i := by
      simpa [hr] using hEndpoint false
    rw [hp, hq] at he
    have hn : planeVector (E.vertex i)-planeVector (E.vertex (E.next i)) =
        -(E.length i • physicalDirection (E.side i)) := by
      rw [← G.step]
      abel
    rw [hn, ← smul_neg] at he
    funext k
    have hk := congrFun he k
    change E.length i * _ = E.length i * _ at hk
    exact mul_left_cancel₀ (ne_of_gt (E.positive i)) hk

private theorem motionCoefficients_of_squareDirection (f : Plane ≃ᵢ Plane) (s : Fin 4)
    (hm : ∀ k : Fin 2, ((Delta.motionUnit f).val *ᵥ squareDirection s) k ∈ Zeta.realCyclotomic) :
    ∀ i j, Gamma.motionCoef f i j ∈ Zeta.realCyclotomic := by
  fin_cases s
  · apply motionCoefficients_of_column f 0
    intro k
    have h := hm k
    change (∑ l : Fin 2, Gamma.motionCoef f k l * squareDirection 0 l) ∈
      Zeta.realCyclotomic at h
    rw [Fin.sum_univ_two] at h
    simp [squareDirection] at h
    exact Zeta.realCyclotomic.neg_mem h
  · apply motionCoefficients_of_column f 1
    intro k
    have h := hm k
    change (∑ l : Fin 2, Gamma.motionCoef f k l * squareDirection 1 l) ∈
      Zeta.realCyclotomic at h
    rw [Fin.sum_univ_two] at h
    simp [squareDirection] at h
    exact Zeta.realCyclotomic.neg_mem h
  · apply motionCoefficients_of_column f 0
    intro k
    have h := hm k
    change (∑ l : Fin 2, Gamma.motionCoef f k l * squareDirection 2 l) ∈
      Zeta.realCyclotomic at h
    simpa [Fin.sum_univ_two, squareDirection] using h
  · apply motionCoefficients_of_column f 1
    intro k
    have h := hm k
    change (∑ l : Fin 2, Gamma.motionCoef f k l * squareDirection 3 l) ∈
      Zeta.realCyclotomic at h
    simpa [Fin.sum_univ_two, squareDirection] using h

theorem alignment_coefficients_mem (paths : ExteriorSidePaths E)
    (G : RawExteriorGeometry paths) :
    ∀ i j, Gamma.motionCoef H.alignment i j∈Zeta.realCyclotomic := by
  have ht := (onSource_iff_side E H.alignIndex).1 H.alignCross.1
  have hs : ¬ (E.side (E.mate H.alignIndex)).val<3 :=
    fun h => H.alignCross.2 ((onSource_iff_side E _).2 h)
  let r : Fin 3 := ⟨(E.side H.alignIndex).val,ht⟩
  let s : Fin 4 := ⟨(E.side (E.mate H.alignIndex)).val-3,by omega⟩
  have he := alignment_cross_direction H paths G
  change (Delta.motionUnit H.alignment).val *ᵥ physicalDirection (E.side (E.mate H.alignIndex))=
    if E.reverseEnds H.alignIndex then -physicalDirection (E.side H.alignIndex)
    else physicalDirection (E.side H.alignIndex) at he
  have hm (k : Fin 2) : ((Delta.motionUnit H.alignment).val *ᵥ squareDirection s) k∈
      Zeta.realCyclotomic := by
    have h := congrFun he k
    simp only [physicalDirection,dif_pos ht,dif_neg hs] at h
    change ((Delta.motionUnit H.alignment).val *ᵥ squareDirection s) k =
      (if E.reverseEnds H.alignIndex then -triangleDirection r else triangleDirection r) k at h
    rw [h]
    cases hr : E.reverseEnds H.alignIndex
    · simpa [hr] using triangleDirection_mem r k
    · simpa [hr] using Zeta.realCyclotomic.neg_mem (triangleDirection_mem r k)
  exact motionCoefficients_of_squareDirection H.alignment s hm

theorem alignedDirection_mem (paths : ExteriorSidePaths E)
    (G : RawExteriorGeometry paths) (r : Fin 7) (j : Fin 2) :
    alignedDirection H r j∈Zeta.realCyclotomic := by
  by_cases hr : r.val<3
  · simpa [alignedDirection,physicalDirection,hr] using triangleDirection_mem ⟨r.val,hr⟩ j
  · simp only [alignedDirection,if_neg hr,physicalDirection,dif_neg hr]
    change (∑ k : Fin 2, Gamma.motionCoef H.alignment j k*
      squareDirection ⟨r.val-3,by omega⟩ k)∈Zeta.realCyclotomic
    exact Zeta.realCyclotomic.sum_mem (fun k _ =>
      Zeta.realCyclotomic.mul_mem (alignment_coefficients_mem H paths G j k) (squareDirection_mem _ k))

theorem alignedUnitTip_mem (paths : ExteriorSidePaths E)
    (G : RawExteriorGeometry paths) (r : Fin 7) (j : Fin 2) :
    alignedUnitTip H r j∈Zeta.realCyclotomic := by
  by_cases hr : r.val<3
  · simp [alignedUnitTip,hr]
  · simp only [alignedUnitTip,dif_neg hr]
    change (∑ k : Fin 2, Gamma.motionCoef H.alignment j k*
      squareUnitTip ⟨r.val-3,by omega⟩ k)∈Zeta.realCyclotomic
    exact Zeta.realCyclotomic.sum_mem (fun k _ =>
      Zeta.realCyclotomic.mul_mem (alignment_coefficients_mem H paths G j k) (squareUnitTip_mem _ k))

def actualChart (R : RationalMotionCoefficients H) (paths : ExteriorSidePaths E)
    (G : RawExteriorGeometry paths) : CoordinateChart H :=
  chartOfCoefficients H R
    (fun r j => ⟨_,alignedDirection_mem H paths G r j⟩)
    (fun r j => ⟨_,alignedUnitTip_mem H paths G r j⟩)

theorem actualChart_step (R : RationalMotionCoefficients H) (paths : ExteriorSidePaths E)
    (G : RawExteriorGeometry paths) (i : Fin (2*E.m)) (j : Fin 2) :
    chartPoint H (H.alignment 0) (E.next i) j-chartPoint H (H.alignment 0) i j=
      ((actualChart H R paths G).direction (E.side i) j : ℝ)*E.length i := by
  have he := congrFun ((directedTangentsOfGeometry H paths G).displacement i) j
  change alignedVertex H (E.next i) j-alignedVertex H i j=
    E.length i*alignedDirection H (E.side i) j at he
  change chartPoint H (H.alignment 0) (E.next i) j-chartPoint H (H.alignment 0) i j=
    alignedDirection H (E.side i) j*E.length i
  by_cases hi : E.onSource i
  · simpa [chartPoint,alignedVertex,onSource_next,hi,mul_comm] using he
  · simp only [chartPoint,alignedVertex,onSource_next,hi,if_false,PiLp.sub_apply] at he ⊢
    linarith only [he]

theorem actualChart_tip (R : RationalMotionCoefficients H) (paths : ExteriorSidePaths E)
    (G : RawExteriorGeometry paths) (r : Fin 7) (j : Fin 2) :
    chartPoint H (H.alignment 0) ((actualChart H R paths G).tip r) j=
      if r.val<3 then ((actualChart H R paths G).sourceTip r j : ℝ)
      else equalAreaSide*((actualChart H R paths G).targetTipUnit r j : ℝ) := by
  let A := actualChart H R paths G
  change chartPoint H (H.alignment 0) (A.tip r) j=
    if r.val<3 then (A.sourceTip r j : ℝ) else equalAreaSide*(A.targetTipUnit r j : ℝ)
  have he : A.tip r=paths.head r := Option.some.inj ((A.tipExact r).symm.trans (paths.headExact r))
  have hside : E.side (paths.head r)=r :=
    ((E.tipAtSideStart r (paths.head r)).1 (paths.headExact r)).1
  rw [he]
  by_cases hr : r.val<3
  · have hi : E.onSource (paths.head r) := (onSource_iff_side E _).2 (by rw [hside]; exact hr)
    have hp := congrFun (G.tip r) j
    simpa [physicalTip,planeVector,hr,chartPoint,hi,A.sourceTipExact r j hr] using hp
  · have hi : ¬ E.onSource (paths.head r) :=
      fun h => hr (by simpa [hside] using (onSource_iff_side E _).1 h)
    have hp := motionUnit_difference H.alignment (0 : Plane) (E.vertex (paths.head r))
    have hz : planeVector (0 : Plane)=0 := by funext k; rfl
    rw [hz,sub_zero,G.tip] at hp
    simp only [physicalTip,dif_neg hr,mulVec_real_smul] at hp
    have hk := congrFun hp j
    have hk' : equalAreaSide*alignedUnitTip H r j =
      H.alignment (E.vertex (paths.head r)) j-H.alignment 0 j := by
      simpa [alignedUnitTip,hr,planeVector,Pi.smul_apply,smul_eq_mul,Pi.sub_apply] using hk
    simp only [chartPoint,hi,if_false,PiLp.sub_apply,hr]
    change H.alignment (E.vertex (paths.head r)) j-H.alignment 0 j =
      equalAreaSide*alignedUnitTip H r j
    exact hk'.symm

end Chart
end CurvedDudeney.Epsilon
