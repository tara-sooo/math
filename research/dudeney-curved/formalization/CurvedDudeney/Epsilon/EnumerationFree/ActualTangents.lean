import CurvedDudeney.Epsilon.EnumerationFree.CycleFrames
import CurvedDudeney.Epsilon.EnumerationFree.SidePaths
import CurvedDudeney.Delta.EnumerationFree.MotionWords

set_option autoImplicit false
noncomputable section
namespace CurvedDudeney.Epsilon
open EnumerationFree
open scoped BigOperators Matrix Classical

def vectorCoord (v : Vec2) : Coord := (v 0,v 1)

def planeVector (p : Plane) : Vec2 := fun j => p j

theorem mulVec_real_smul (A : Matrix (Fin 2) (Fin 2) ℝ) (t : ℝ) (v : Vec2) :
    A *ᵥ (t • v)=t • (A *ᵥ v) := by
  exact A.mulVecLin.map_smul t v

theorem det_mulVec_pair (A : Matrix (Fin 2) (Fin 2) ℝ) (u v : Vec2) :
    coordDet (vectorCoord (A *ᵥ u)) (vectorCoord (A *ᵥ v)) =
      A.det*coordDet (vectorCoord u) (vectorCoord v) := by
  simp only [vectorCoord,coordDet,Matrix.mulVec,dotProduct,Fin.sum_univ_two,
    Matrix.det_fin_two]
  ring

/-- A real orthogonal 2-by-2 matrix of determinant one has the scalar
rotation form, without choosing an angle or assuming a finite order. -/
theorem rotation_entries (A : Matrix (Fin 2) (Fin 2) ℝ)
    (ho : A.transpose*A=1) (hd : A.det=1) :
    A 1 1=A 0 0 ∧ A 0 1= -A 1 0 := by
  have hn := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ => M 0 0) ho
  have hz := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ => M 0 1) ho
  change (∑ k : Fin 2, A k 0*A k 0)=1 at hn
  change (∑ k : Fin 2, A k 0*A k 1)=0 at hz
  rw [Fin.sum_univ_two] at hn hz
  rw [Matrix.det_fin_two] at hd
  constructor
  · calc
      A 1 1 = (A 0 0*A 0 0+A 1 0*A 1 0)*A 1 1 := by rw [hn,one_mul]
      _ = A 0 0*(A 0 0*A 1 1-A 0 1*A 1 0)+
          A 1 0*(A 0 0*A 0 1+A 1 0*A 1 1) := by ring
      _ = A 0 0 := by rw [hd,hz]; ring
  · calc
      A 0 1 = (A 0 0*A 0 0+A 1 0*A 1 0)*A 0 1 := by rw [hn,one_mul]
      _ = A 0 0*(A 0 0*A 0 1+A 1 0*A 1 1)-
          A 1 0*(A 0 0*A 1 1-A 0 1*A 1 0) := by ring
      _ = -A 1 0 := by rw [hz,hd]; ring

theorem nonidentity_rotation_fixed_zero (A : LinearGroup)
    (ho : A.val.transpose*A.val=1) (hd : A.val.det=1) (hne : A≠1)
    (v : Vec2) (hv : A.val *ᵥ v=v) : v=0 := by
  obtain ⟨hc,hb⟩ := rotation_entries A.val ho hd
  have hn : A.val 0 0≠1 ∨ A.val 1 0≠0 := by
    by_contra h
    push Not at h
    apply hne
    apply Units.ext
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [h.1,h.2,hc,hb]
  have h0 := congrFun hv 0
  have h1 := congrFun hv 1
  change (∑ k : Fin 2, A.val 0 k*v k)=v 0 at h0
  change (∑ k : Fin 2, A.val 1 k*v k)=v 1 at h1
  rw [Fin.sum_univ_two,hb] at h0
  rw [Fin.sum_univ_two,hc] at h1
  obtain ⟨hx,hy⟩ := rotation_fixed_zero (A.val 0 0) (A.val 1 0) (v 0) (v 1)
    hn (by linarith only [h0]) h1
  funext j
  fin_cases j
  · exact hx
  · exact hy

/-- The three positive triangle directions, fixed by the actual source
coordinates, not by a candidate matching. -/
def triangleDirection (i : Fin 3) : Vec2 :=
  fun j => if i=0 then (if j=0 then 1 else 0)
    else if i=1 then (if j=0 then -1/2 else Real.sqrt 3/2)
    else (if j=0 then -1/2 else -Real.sqrt 3/2)

theorem triangleDirection_no_opposite (i j : Fin 3) :
    triangleDirection i≠ -triangleDirection j := by
  intro he
  have h := congrFun he 0
  fin_cases i <;> fin_cases j <;> norm_num [triangleDirection] at h

theorem triangleDirection_sum (j : Fin 2) :
    (∑ i : Fin 3, triangleDirection i j)=0 := by
  fin_cases j
  · norm_num [Fin.sum_univ_succ, triangleDirection]
  · norm_num [Fin.sum_univ_succ, triangleDirection]
    rw [if_neg (show (2 : Fin 3) ≠ 1 by decide)]
    ring

theorem triangleDirection_step (i : Fin 3) :
    triangleVertex (i+1)=coordStep (triangleVertex i)
      (vectorCoord (triangleDirection i)) 2 := by
  fin_cases i <;> apply Prod.ext <;>
    norm_num [triangleVertex,coordStep,vectorCoord,triangleDirection,Fin.add_def]
  all_goals ring

section ActualTangent
variable {D : Three} {I : Incidence D} {F : Skeleton I}
  {W : WholeArcPartition F} {S : SynchronizedIncidence W}
  {E : ExteriorData S} {C : CornerComponents E} {Q : EndpointClasses C}
  {B : StripWords Q} (H : HolonomyData B)

def alignedReturnMotion (i : Fin (2*E.m)) : Plane ≃ᵢ Plane :=
  let f := pathMotion (syncPath S (E.leaf i)) (syncPath S (E.leaf i)).length
  if E.onSource i then
    if E.onSource (E.mate i) then f else f.trans H.alignment
  else
    if E.onSource (E.mate i) then H.alignment.symm.trans f
    else (H.alignment.symm.trans f).trans H.alignment

theorem returnLinear_motionUnit (i : Fin (2*E.m)) :
    H.returnLinear i=Delta.motionUnit (alignedReturnMotion H i) := by
  apply Units.ext
  exact H.returnExact i

theorem returnLinear_orthogonal (i : Fin (2*E.m)) :
    (H.returnLinear i).val.transpose*(H.returnLinear i).val=1 := by
  rw [returnLinear_motionUnit]
  exact Delta.motionUnit_orthogonal _

def alignedVertex (i : Fin (2*E.m)) : Plane :=
  if E.onSource i then E.vertex i else H.alignment (E.vertex i)

theorem onSource_next (i : Fin (2*E.m)) :
    E.onSource (E.next i) ↔ E.onSource i := by
  unfold ExteriorData.onSource
  rw [E.nextPlacement]

theorem alignedReturn_start (P : PreservingData H) (i : Fin (2*E.m)) :
    alignedReturnMotion H i (alignedVertex H i)=alignedVertex H (E.next (E.mate i)) := by
  have h := E.transportEndpoints i false
  simp [P.reversed] at h
  by_cases hi : E.onSource i <;> by_cases hj : E.onSource (E.mate i) <;>
    simp [alignedReturnMotion,alignedVertex,hi,hj,onSource_next,h]

theorem alignedReturn_end (P : PreservingData H) (i : Fin (2*E.m)) :
    alignedReturnMotion H i (alignedVertex H (E.next i))=alignedVertex H (E.mate i) := by
  have h := E.transportEndpoints i true
  simp [P.reversed] at h
  by_cases hi : E.onSource i <;> by_cases hj : E.onSource (E.mate i) <;>
    simp [alignedReturnMotion,alignedVertex,hi,hj,onSource_next,h]

theorem motionUnit_difference (f : Plane ≃ᵢ Plane) (p q : Plane) :
    (Delta.motionUnit f).val *ᵥ (planeVector q-planeVector p)=
      planeVector (f q)-planeVector (f p) := by
  funext j
  have hp := Gamma.motion_coordinates f p j
  have hq := Gamma.motion_coordinates f q j
  change (∑ k : Fin 2, Gamma.motionCoef f j k*(q k-p k))=f q j-f p j
  rw [Fin.sum_univ_two]
  linarith only [hp,hq]

/-- Actual directed tangents, as a geometric input from the side interval
construction. This supplies displacement in physical (aligned) coordinates,
not equations about artificial separated solutions. -/
structure DirectedTangents where
  direction : Fin 7 → Vec2
  sourceExact : ∀ i : Fin 3, direction (sourceRow i)=triangleDirection i
  displacement : ∀ i, planeVector (alignedVertex H (E.next i))-
    planeVector (alignedVertex H i)=E.length i • direction (E.side i)

theorem actual_tangent_reverse (P : PreservingData H) (T : DirectedTangents H)
    (i : Fin (2*E.m)) :
    (H.returnLinear i).val *ᵥ T.direction (E.side i)=
      -T.direction (E.side (E.mate i)) := by
  have he := motionUnit_difference (alignedReturnMotion H i)
    (alignedVertex H i) (alignedVertex H (E.next i))
  rw [alignedReturn_end H P,alignedReturn_start H P,← returnLinear_motionUnit H,
    T.displacement,mulVec_real_smul] at he
  have hm := T.displacement (E.mate i)
  rw [E.mateLength] at hm
  have hneg : planeVector (alignedVertex H (E.mate i))-
      planeVector (alignedVertex H (E.next (E.mate i)))=
      -(E.length i • T.direction (E.side (E.mate i))) := by
    rw [← hm]
    abel
  rw [hneg,← smul_neg] at he
  funext j
  have hj := congrFun he j
  change E.length i * ((H.returnLinear i).val *ᵥ T.direction (E.side i)) j =
    E.length i * (-T.direction (E.side (E.mate i))) j at hj
  exact mul_left_cancel₀ (ne_of_gt (E.positive i)) hj

theorem source_return_nonidentity (P : PreservingData H) (T : DirectedTangents H)
    (i : Fin (2*E.m)) (h0 : E.onSource i) (h1 : E.onSource (E.mate i)) :
    H.returnLinear i≠1 := by
  intro he
  have h := actual_tangent_reverse H P T i
  rw [he,Units.val_one,Matrix.one_mulVec] at h
  have hs0 := (onSource_iff_side E i).1 h0
  have hs1 := (onSource_iff_side E (E.mate i)).1 h1
  let r : Fin 3 := ⟨(E.side i).val,hs0⟩
  let s : Fin 3 := ⟨(E.side (E.mate i)).val,hs1⟩
  have hr : sourceRow r=E.side i := Fin.ext rfl
  have hs : sourceRow s=E.side (E.mate i) := Fin.ext rfl
  rw [← hr,← hs,T.sourceExact,T.sourceExact] at h
  exact triangleDirection_no_opposite r s h

theorem source_return_fixed_zero (P : PreservingData H) (T : DirectedTangents H)
    (i : Fin (2*E.m)) (h0 : E.onSource i) (h1 : E.onSource (E.mate i)) :
    ∀ v : Vec2, (H.returnLinear i).val *ᵥ v=v → v=0 :=
  nonidentity_rotation_fixed_zero _ (returnLinear_orthogonal H i)
    (P.returnDet i) (source_return_nonidentity H P T i h0 h1)

/-- Construct the anchor required by the already verified exactness proof
from the actual length budget and directed triangle tangents. -/
theorem exactness_of_actual_circuit (P : PreservingData H)
    (A : EndpointCircuitSupply H) (T : DirectedTangents H)
    (h : IdentityHolonomy H) (hc : Q.c+2=E.m) :
    LinearMap.range (d0 (framesOfCircuit H P A h))=
      LinearMap.ker (d1 (framesOfCircuit H P A h)) := by
  obtain ⟨e,h0,h1⟩ := source_pair_exists E
  apply vector_exactness_of_anchor _ hc e h0 h1
  have hs0 := (faceOf_zero_iff E _).1 h0
  have hs1 := (faceOf_zero_iff E _).1 h1
  exact source_return_fixed_zero H P T (firstOccurrence E e) hs0
    (by rwa [mate_firstOccurrence])

end ActualTangent
end CurvedDudeney.Epsilon
