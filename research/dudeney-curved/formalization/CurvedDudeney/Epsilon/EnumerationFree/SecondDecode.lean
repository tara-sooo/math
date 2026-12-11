import CurvedDudeney.Epsilon.EnumerationFree.ActualTangents

set_option autoImplicit false
noncomputable section
namespace CurvedDudeney.Epsilon
open EnumerationFree
open scoped BigOperators Matrix Classical

theorem finRange_sum_map {n : ℕ} (f : Fin n → ℝ) :
    ((List.finRange n).map f).sum=∑ i : Fin n, f i := by
  classical
  rw [← List.sum_toFinset f (List.nodup_finRange n)]
  have he : (List.finRange n).toFinset=Finset.univ := by ext i; simp
  rw [he]

section Signed
variable {D : Three} {I : Incidence D} {F : Skeleton I}
  {W : WholeArcPartition F} {S : SynchronizedIncidence W}
  {E : ExteriorData S} {C : CornerComponents E} {Q : EndpointClasses C}
  {B : StripWords Q} (H : HolonomyData B)

abbrev LengthField := (⊥ : Subfield ℝ)

def signedOccurrence (T : DirectedTangents H) (x : Fin E.m → LengthField)
    (i : Fin (2*E.m)) : Vec2 :=
  occurrenceWeight E x i • T.direction (E.side i)

def signedPairVectors (T : DirectedTangents H) (x : Fin E.m → LengthField) :
    PairVectors E.m := fun e => signedOccurrence H T x (firstOccurrence E e)

theorem signed_second (P : PreservingData H) (T : DirectedTangents H)
    (x : Fin E.m → LengthField) (e : Fin E.m) :
    signedOccurrence H T x (secondOccurrence E e)=
      -((H.returnLinear (firstOccurrence E e)).val *ᵥ signedPairVectors H T x e) := by
  have h := actual_tangent_reverse H P T (firstOccurrence E e)
  rw [mate_firstOccurrence] at h
  have hw := occurrenceWeight_mate E x (firstOccurrence E e)
  rw [mate_firstOccurrence] at hw
  change occurrenceWeight E x (secondOccurrence E e) • _ =
    -((H.returnLinear (firstOccurrence E e)).val *ᵥ
      (occurrenceWeight E x (firstOccurrence E e) • _))
  rw [hw, mulVec_real_smul, h, smul_neg, neg_neg]

theorem signed_side_total (x : Fin E.m → LengthField)
    (hx : sidePairMatrix E LengthField *ᵥ x=Ttotals LengthField) (r : Fin 7) :
    (∑ i : Fin (2*E.m), if E.side i=r then occurrenceWeight E x i else 0)=
      if r.val<3 then 2 else 0 := by
  rw [sidePair_decode_row E x _ hx]
  by_cases hr : r.val<3 <;> simp [Ttotals,hr,subfield_coe_two]

theorem signed_side_list_total (x : Fin E.m → LengthField)
    (hx : sidePairMatrix E LengthField *ᵥ x=Ttotals LengthField) (r : Fin 7) :
    ((E.sideOrder r).map (occurrenceWeight E x)).sum=
      if r.val<3 then 2 else 0 := by
  classical
  have hn := E.sidePerm.symm.nodup (List.nodup_finRange (2*E.m))
  have hnd := (List.nodup_flatMap.mp hn).1 r (by simp)
  rw [← List.sum_toFinset _ hnd]
  have hf : (E.sideOrder r).toFinset=Finset.univ.filter (fun i => E.side i=r) := by
    ext i
    simp [E.sideExact]
  rw [hf,Finset.sum_filter]
  exact signed_side_total (E:=E) x hx r

theorem signed_face_zero (T : DirectedTangents H) (x : Fin E.m → LengthField)
    (hx : sidePairMatrix E LengthField *ᵥ x=Ttotals LengthField) (f : Fin 2) :
    (∑ i : Fin (2*E.m), if faceOf E i=f then signedOccurrence H T x i else 0)=0 := by
  classical
  funext j
  simp only [Finset.sum_apply,Pi.zero_apply]
  have h (i : Fin (2*E.m)) :
      (if faceOf E i=f then signedOccurrence H T x i else 0) j =
        (if faceIndex (sidePlacement (E.side i))=f then T.direction (E.side i) j else 0) *
          occurrenceWeight E x i := by
    have hf : faceOf E i=faceIndex (sidePlacement (E.side i)) :=
      congrArg faceIndex (E.placementExact i)
    rw [hf]
    split_ifs <;> simp [signedOccurrence,Pi.smul_apply,smul_eq_mul,mul_comm]
  simp_rw [h]
  let weight (r : Fin 7) : ℝ := if faceIndex (sidePlacement r) = f then T.direction r j else 0
  change (∑ i, weight (E.side i) * occurrenceWeight E x i) = 0
  rw [weighted_side_sum E (occurrenceWeight E x) weight]
  unfold weight
  simp_rw [signed_side_total (E:=E) x hx]
  have hd0 := congrFun (T.sourceExact 0) j
  have hd1 := congrFun (T.sourceExact 1) j
  have hd2 := congrFun (T.sourceExact 2) j
  change T.direction 0 j=triangleDirection 0 j at hd0
  change T.direction 1 j=triangleDirection 1 j at hd1
  change T.direction 2 j=triangleDirection 2 j at hd2
  fin_cases f
  · norm_num [Fin.sum_univ_succ, sidePlacement, faceIndex, hd0, hd1, hd2, triangleDirection]
    have h20 : (2 : Fin 3) ≠ 0 := by decide
    have h21 : (2 : Fin 3) ≠ 1 := by decide
    simp only [if_neg h20, if_neg h21]
    split_ifs <;> ring
  · norm_num [Fin.sum_univ_succ, sidePlacement, faceIndex]

theorem signed_vectors_closed (P : PreservingData H) (A : EndpointCircuitSupply H)
    (T : DirectedTangents H) (h : IdentityHolonomy H) (x : Fin E.m → LengthField)
    (hx : sidePairMatrix E LengthField *ᵥ x=Ttotals LengthField) :
    d1 (framesOfCircuit H P A h) (signedPairVectors H T x)=0 := by
  classical
  funext f
  change d1 (framesOfCircuit H P A h) (signedPairVectors H T x) f=0
  rw [d1_apply]
  calc
    _ = ∑ e : Fin E.m,
        ((if faceOf E (firstOccurrence E e)=f then signedOccurrence H T x (firstOccurrence E e) else 0)+
         (if faceOf E (secondOccurrence E e)=f then signedOccurrence H T x (secondOccurrence E e) else 0)) := by
      apply Finset.sum_congr rfl
      intro e _
      rw [signed_second H P T x e]
      unfold pairContribution signedPairVectors
      change _ - (if faceOf E (secondOccurrence E e)=f then
        (H.returnLinear (firstOccurrence E e)).val *ᵥ signedOccurrence H T x (firstOccurrence E e) else 0)=_
      split_ifs <;> abel
    _ = ∑ i : Fin (2*E.m), if faceOf E i=f then signedOccurrence H T x i else 0 :=
      (sum_two_occurrences E.pairCount
        (fun i => if faceOf E i=f then signedOccurrence H T x i else 0)).symm
    _ = 0 := signed_face_zero H T x hx f

theorem potential_signed_displacement (P : PreservingData H) (A : EndpointCircuitSupply H)
    (T : DirectedTangents H) (h : IdentityHolonomy H) (x : Fin E.m → LengthField)
    (w : Potentials Q.c)
    (hw : d0 (framesOfCircuit H P A h) w=signedPairVectors H T x)
    (i : Fin (2*E.m)) :
    displacement (framesOfCircuit H P A h) w i=signedOccurrence H T x i := by
  rcases occurrence_cases E i with ⟨e,rfl⟩|⟨e,rfl⟩
  · exact (d0_apply _ w e).symm.trans (congrFun hw e)
  · rw [displacement_second,← d0_apply,hw,signed_second H P T x e]
    all_goals rfl

end Signed

section Normalize
variable {D : Three} {I : Incidence D} {F : Skeleton I}
  {W : WholeArcPartition F} {S : SynchronizedIncidence W}
  {E : ExteriorData S} {C : CornerComponents E} {Q : EndpointClasses C}
  {B : StripWords Q} (H : HolonomyData B)

def faceBase (P : ExteriorSidePaths E) (V : VectorFrames Q) (w : Potentials Q.c)
    (f : Fin 2) : Vec2 :=
  if f=0 then potentialAt V w (P.head (sourceRow 0))
  else potentialAt V w (P.head (targetRow 0))

def normalizedPoint (P : ExteriorSidePaths E) (V : VectorFrames Q) (w : Potentials Q.c)
    (i : Fin (2*E.m)) : Coord :=
  vectorCoord (potentialAt V w i-faceBase P V w (faceOf E i))

theorem head_side (P : ExteriorSidePaths E) (r : Fin 7) :
    E.side (P.head r)=r := ((E.tipAtSideStart r (P.head r)).1 (P.headExact r)).1

theorem normalized_source_zero (P : ExteriorSidePaths E) (V : VectorFrames Q)
    (w : Potentials Q.c) :
    normalizedPoint P V w (P.head (sourceRow 0))=triangleVertex 0 := by
  have hf : faceOf E (P.head (sourceRow 0))=0 := (faceOf_zero_iff E _).2
    ((onSource_iff_side E _).2 (by rw [head_side P]; decide))
  simp [normalizedPoint,faceBase,hf,vectorCoord,triangleVertex]

theorem normalized_target_zero (P : ExteriorSidePaths E) (V : VectorFrames Q)
    (w : Potentials Q.c) :
    normalizedPoint P V w (P.head (targetRow 0))=(0,0) := by
  have hf : faceOf E (P.head (targetRow 0))≠0 := by
    intro hz
    have he := (onSource_iff_side E _).1 ((faceOf_zero_iff E _).1 hz)
    rw [head_side P] at he
    norm_num [targetRow] at he
  simp [normalizedPoint,faceBase,hf,vectorCoord]

theorem normalized_step (P : PreservingData H) (A : EndpointCircuitSupply H)
    (T : DirectedTangents H) (h : IdentityHolonomy H) (paths : ExteriorSidePaths E)
    (x : Fin E.m → LengthField) (w : Potentials Q.c)
    (hw : d0 (framesOfCircuit H P A h) w=signedPairVectors H T x)
    (i : Fin (2*E.m)) :
    normalizedPoint paths (framesOfCircuit H P A h) w (E.next i)=
      coordStep (normalizedPoint paths (framesOfCircuit H P A h) w i)
        (vectorCoord (T.direction (E.side i))) (occurrenceWeight E x i) := by
  have he := potential_signed_displacement H P A T h x w hw i
  apply Prod.ext
  · have h0 := congrFun he 0
    simp only [displacement,signedOccurrence,Pi.sub_apply,Pi.smul_apply,smul_eq_mul] at h0
    simp only [normalizedPoint,coordStep,vectorCoord,Pi.sub_apply,faceOf_next]
    linarith only [h0]
  · have h1 := congrFun he 1
    simp only [displacement,signedOccurrence,Pi.sub_apply,Pi.smul_apply,smul_eq_mul] at h1
    simp only [normalizedPoint,coordStep,vectorCoord,Pi.sub_apply,faceOf_next]
    linarith only [h1]

/-- Translation of the two face origins is independent. This restores the
prescribed triangle tips and collapsed square tips without changing the
sum of determinant contributions. -/
def normalizedSides (P : PreservingData H) (A : EndpointCircuitSupply H)
    (T : DirectedTangents H) (h : IdentityHolonomy H) (paths : ExteriorSidePaths E)
    (x : Fin E.m → LengthField) (hx : sidePairMatrix E LengthField *ᵥ x=Ttotals LengthField)
    (w : Potentials Q.c) (hw : d0 (framesOfCircuit H P A h) w=signedPairVectors H T x) :
    CollapsedSides := by
  let V := framesOfCircuit H P A h
  let p := normalizedPoint paths V w
  have hs := normalized_step H P A T h paths x w hw
  have ht (i : Fin 3) : p (paths.head (sourceRow (i+1)))=
      coordStep (p (paths.head (sourceRow i))) (vectorCoord (triangleDirection i)) 2 := by
    have he := chain_displacement (paths.source i) p (occurrenceWeight E x)
      (vectorCoord (T.direction (sourceRow i)))
      (fun k hk => by rw [← (E.sideExact _ _).1 hk]; exact hs k)
    have hi : (sourceRow i).val < 3 := i.isLt
    rw [signed_side_list_total (E:=E) x hx, T.sourceExact, if_pos hi] at he
    exact he
  have hT0 : p (paths.head (sourceRow 0))=triangleVertex 0 :=
    normalized_source_zero paths V w
  have hT1 : p (paths.head (sourceRow 1))=triangleVertex 1 := by
    have he := ht 0
    rw [hT0,← triangleDirection_step] at he
    exact he
  have hT2 : p (paths.head (sourceRow 2))=triangleVertex 2 := by
    have he := ht 1
    rw [hT1,← triangleDirection_step] at he
    exact he
  have hS (i : Fin 4) : p (paths.head (targetRow (i-1)))=p (paths.head (targetRow i)) := by
    have he := chain_displacement (paths.target i) p (occurrenceWeight E x)
      (vectorCoord (T.direction (targetRow i)))
      (fun k hk => by rw [← (E.sideExact _ _).1 hk]; exact hs k)
    have hn : ¬ (targetRow i).val<3 := by change ¬ i.val+3<3; omega
    rw [signed_side_list_total (E:=E) x hx,if_neg hn] at he
    simpa [coordStep] using he
  have hS0 : p (paths.head (targetRow 0))=(0,0) := normalized_target_zero paths V w
  have hS3 : p (paths.head (targetRow 3))=(0,0) := (hS 0).trans hS0
  have hS2 : p (paths.head (targetRow 2))=(0,0) := (hS 3).trans hS3
  have hS1 : p (paths.head (targetRow 1))=(0,0) := (hS 2).trans hS2
  exact collapsedSidesOfPaths paths p (occurrenceWeight E x)
    (fun r => vectorCoord (T.direction r)) true hs
    (by
      intro i
      fin_cases i
      · exact hT0
      · exact hT1
      · exact hT2)
    (by
      intro i
      fin_cases i
      · exact hS0
      · exact hS1
      · exact hS2
      · exact hS3)

theorem raw_pair_det_cancel (V : VectorFrames Q)
    (hd : ∀ e, (V.pairLinear e).val.det=1) (w : Potentials Q.c) (e : Fin E.m) :
    coordDet (vectorCoord (potentialAt V w (secondOccurrence E e)))
      (vectorCoord (potentialAt V w (E.next (secondOccurrence E e)))) =
    -coordDet (vectorCoord (potentialAt V w (firstOccurrence E e)))
      (vectorCoord (potentialAt V w (E.next (firstOccurrence E e)))) := by
  rw [potential_secondStart,potential_secondEnd,det_mulVec_pair,hd,one_mul,coordDet_reverse]

theorem normalized_det_zero (paths : ExteriorSidePaths E) (V : VectorFrames Q)
    (hd : ∀ e, (V.pairLinear e).val.det=1) (w : Potentials Q.c) :
    (∑ i : Fin (2*E.m), coordDet (normalizedPoint paths V w i)
      (normalizedPoint paths V w (E.next i)))=0 := by
  classical
  let raw (i : Fin (2*E.m)) := coordDet (vectorCoord (potentialAt V w i))
    (vectorCoord (potentialAt V w (E.next i)))
  let g (i : Fin (2*E.m)) := coordDet (vectorCoord (faceBase paths V w (faceOf E i)))
    (vectorCoord (potentialAt V w i))
  have hr : (∑ i, raw i)=0 := by
    rw [sum_two_occurrences E.pairCount raw]
    apply Finset.sum_eq_zero
    intro e _
    change raw (firstOccurrence E e)+raw (secondOccurrence E e)=0
    unfold raw
    rw [raw_pair_det_cancel V hd w e]
    abel
  have he (i : Fin (2*E.m)) : coordDet (normalizedPoint paths V w i)
      (normalizedPoint paths V w (E.next i))=raw i+g i-g (E.next i) := by
    simp only [normalizedPoint,raw,g,vectorCoord,coordDet,Pi.sub_apply,faceOf_next]
    ring
  simp_rw [he]
  rw [Finset.sum_sub_distrib,Finset.sum_add_distrib,Equiv.sum_comp E.next g,hr]
  ring

end Normalize
end CurvedDudeney.Epsilon
