import CurvedDudeney.Epsilon.EnumerationFree.LengthBudget

set_option autoImplicit false
noncomputable section
namespace CurvedDudeney.Epsilon
open EnumerationFree
open scoped BigOperators Matrix Classical

theorem unit_mulVec_surjective (A : LinearGroup) :
    Function.Surjective (fun v : Vec2 => A.val *ᵥ v) := by
  intro y
  refine ⟨(A⁻¹).val *ᵥ y,?_⟩
  change A.val *ᵥ ((A⁻¹).val *ᵥ y)=y
  rw [Matrix.mulVec_mulVec, ← Units.val_mul, mul_inv_cancel,
    Units.val_one, Matrix.one_mulVec]

theorem two_distinct_faces (a b : Fin 2) (h : a≠b) :
    (a=0 ∧ b=1) ∨ (a=1 ∧ b=0) := by
  fin_cases a <;> fin_cases b <;> simp_all

section Exactness
variable {D : Three} {I : Incidence D} {F : Skeleton I}
  {W : WholeArcPartition F} {S : SynchronizedIncidence W}
  {E : ExteriorData S} {C : CornerComponents E} {Q : EndpointClasses C}
  (B : VectorFrames Q)

theorem pairContribution_zero (e : Fin E.m) (f : Fin 2) :
    pairContribution B e 0 f=0 := by
  unfold pairContribution
  split_ifs <;> simp [Matrix.mulVec_zero]

theorem d1_single (e : Fin E.m) (v : Vec2) (f : Fin 2) :
    d1 B (Pi.single e v) f=pairContribution B e v f := by
  classical
  rw [d1_apply,Finset.sum_eq_single e]
  · simp
  · intro e' _ hn
    have hz : (Pi.single e v : PairVectors E.m) e'=0 := by
      simp [Pi.single,hn]
    rw [hz,pairContribution_zero]
  · simp

/-- Surjectivity is constructive: use a cross pair to prescribe the
target sum, and a source-source pair to correct the source sum. -/
theorem vector_d1_surjective (eT : Fin E.m)
    (ht0 : faceOf E (firstOccurrence E eT)=0)
    (ht1 : faceOf E (secondOccurrence E eT)=0)
    (hfixed : ∀ v : Vec2, (B.pairLinear eT).val *ᵥ v=v → v=0) :
    Function.Surjective (d1 B) := by
  classical
  intro y
  obtain ⟨eX,hX⟩ := cross_pair_exists E
  have hx : ∃ v : Vec2, pairContribution B eX v 1=y 1 := by
    rcases two_distinct_faces _ _ hX with ⟨h0,h1⟩|⟨h0,h1⟩
    · obtain ⟨v,hv⟩ := unit_mulVec_surjective (B.pairLinear eX) (-y 1)
      exact ⟨v,by simp [pairContribution,h0,h1,hv]⟩
    · exact ⟨y 1,by simp [pairContribution,h0,h1]⟩
  obtain ⟨vX,hvX⟩ := hx
  obtain ⟨vT,hvT⟩ := rotation_difference_surjective (B.pairLinear eT)
    hfixed (y 0-pairContribution B eX vX 0)
  refine ⟨Pi.single eT vT+Pi.single eX vX,?_⟩
  rw [map_add]
  funext f
  change d1 B (Pi.single eT vT) f+d1 B (Pi.single eX vX) f=y f
  rw [d1_single,d1_single]
  fin_cases f
  · have ht : pairContribution B eT vT 0=vT-(B.pairLinear eT).val *ᵥ vT := by
      simp [pairContribution,ht0,ht1]
    change pairContribution B eT vT 0+pairContribution B eX vX 0=y 0
    change vT-(B.pairLinear eT).val *ᵥ vT=y 0-pairContribution B eX vX 0 at hvT
    rw [ht,hvT]
    abel
  · have ht : pairContribution B eT vT 1=0 := by
      simp [pairContribution,ht0,ht1]
    change pairContribution B eT vT 1+pairContribution B eX vX 1=y 1
    rw [ht,hvX,zero_add]

/-- All linear-algebraic obligations of the second area argument,
given compatible endpoint frames and a source-source pair whose
linear action has trivial fixed space. -/
theorem vector_exactness_of_anchor (hc : Q.c+2=E.m) (eT : Fin E.m)
    (ht0 : faceOf E (firstOccurrence E eT)=0)
    (ht1 : faceOf E (secondOccurrence E eT)=0)
    (hfixed : ∀ v : Vec2, (B.pairLinear eT).val *ᵥ v=v → v=0) :
    LinearMap.range (d0 B)=LinearMap.ker (d1 B) :=
  vector_exactness B hc (vector_d0_injective B eT ht0 ht1 hfixed)
    (vector_d1_surjective B eT ht0 ht1 hfixed) (vector_zeroComposite B)

end Exactness
end CurvedDudeney.Epsilon
