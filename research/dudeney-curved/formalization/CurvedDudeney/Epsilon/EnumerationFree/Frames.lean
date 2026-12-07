import CurvedDudeney.Epsilon.EnumerationFree.PairLengths

set_option autoImplicit false
noncomputable section
namespace CurvedDudeney.Epsilon
open EnumerationFree
open scoped BigOperators Matrix Classical

/-- A unit matrix acts injectively on column vectors. -/
theorem unit_mulVec_injective (A : LinearGroup) :
    Function.Injective (fun v : Vec2 => A.val *ᵥ v) := by
  intro x y h
  have h' := congrArg (fun z : Vec2 => (A⁻¹).val *ᵥ z) h
  simpa only [Matrix.mulVec_mulVec, ← Units.val_mul, inv_mul_cancel,
    Units.val_one, Matrix.one_mulVec] using h'

/-- A nonidentity planar rotation has no nonzero fixed vector.
The displayed scalar form is sufficient without any angle parametrization. -/
theorem rotation_fixed_zero (a b x y : ℝ) (hn : a≠1 ∨ b≠0)
    (hx : a*x-b*y=x) (hy : b*x+a*y=y) : x=0 ∧ y=0 := by
  have h0 : (a-1)*x-b*y=0 := by linarith only [hx]
  have h1 : b*x+(a-1)*y=0 := by linarith only [hy]
  have hd : (a-1)^2+b^2≠0 := by
    intro h
    have hA : (a-1)^2=0 := by nlinarith only [h,sq_nonneg (a-1),sq_nonneg b]
    have hB : b^2=0 := by nlinarith only [h,sq_nonneg (a-1),sq_nonneg b]
    rw [pow_two] at hA hB
    have ha : a=1 := sub_eq_zero.mp ((mul_eq_zero.mp hA).elim id id)
    have hb : b=0 := (mul_eq_zero.mp hB).elim id id
    exact hn.elim (fun h => h ha) (fun h => h hb)
  have hx' : ((a-1)^2+b^2)*x=0 := by
    calc
      _ = (a-1)*((a-1)*x-b*y)+b*(b*x+(a-1)*y) := by ring
      _ = 0 := by rw [h0,h1]; ring
  have hy' : ((a-1)^2+b^2)*y=0 := by
    calc
      _ = (a-1)*(b*x+(a-1)*y)-b*((a-1)*x-b*y) := by ring
      _ = 0 := by rw [h0,h1]; ring
  exact ⟨(mul_eq_zero.mp hx').resolve_left hd,(mul_eq_zero.mp hy').resolve_left hd⟩

/-- Finite-dimensional right inverse for the difference between identity
and a unit linear action with trivial fixed space. -/
theorem rotation_difference_surjective (A : LinearGroup)
    (hf : ∀ v : Vec2, A.val *ᵥ v=v → v=0) :
    Function.Surjective (fun v : Vec2 => v-A.val *ᵥ v) := by
  let L : Vec2 →ₗ[ℝ] Vec2 := LinearMap.id - A.val.mulVecLin
  have hi : Function.Injective L := by
    intro x y h
    have hz : L (x-y)=0 := by rw [map_sub,h,sub_self]
    change (x-y)-A.val *ᵥ (x-y)=0 at hz
    exact sub_eq_zero.mp (hf _ (sub_eq_zero.mp hz).symm)
  exact LinearMap.surjective_of_injective hi

section Frames
variable {D : Three} {I : Incidence D} {F : Skeleton I}
  {W : WholeArcPartition F} {S : SynchronizedIncidence W}
  {E : ExteriorData S} {C : CornerComponents E} {Q : EndpointClasses C}
  (B : VectorFrames Q)

def faceOf (E : ExteriorData S) (i : Fin (2*E.m)) : Fin 2 :=
  faceIndex (E.leaf i).val.1

theorem faceOf_next (E : ExteriorData S) (i : Fin (2*E.m)) :
    faceOf E (E.next i)=faceOf E i :=
  congrArg faceIndex (E.nextPlacement i)

theorem faceIndex_injective : Function.Injective faceIndex := by
  intro p q h
  cases p <;> cases q <;> simp [faceIndex] at h ⊢

def potentialAt (w : Potentials Q.c) (i : Fin (2*E.m)) : Vec2 :=
  (B.frame i).val *ᵥ w (Q.classOf i)

def displacement (w : Potentials Q.c) (i : Fin (2*E.m)) : Vec2 :=
  potentialAt B w (E.next i)-potentialAt B w i

theorem potential_secondEnd (w : Potentials Q.c) (e : Fin E.m) :
    potentialAt B w (E.next (secondOccurrence E e)) =
      (B.pairLinear e).val *ᵥ potentialAt B w (firstOccurrence E e) := by
  unfold potentialAt firstOccurrence secondOccurrence
  rw [B.frameStart e,B.preservedStart e,Matrix.mulVec_mulVec,Units.val_mul]

theorem potential_secondStart (w : Potentials Q.c) (e : Fin E.m) :
    potentialAt B w (secondOccurrence E e) =
      (B.pairLinear e).val *ᵥ potentialAt B w (E.next (firstOccurrence E e)) := by
  unfold potentialAt firstOccurrence secondOccurrence
  rw [B.frameEnd e,B.preservedEnd e,Matrix.mulVec_mulVec,Units.val_mul]

theorem displacement_second (w : Potentials Q.c) (e : Fin E.m) :
    displacement B w (secondOccurrence E e) =
      -((B.pairLinear e).val *ᵥ displacement B w (firstOccurrence E e)) := by
  unfold displacement
  rw [potential_secondEnd B w e,potential_secondStart B w e,Matrix.mulVec_sub]
  abel

theorem d0_apply (w : Potentials Q.c) (e : Fin E.m) :
    d0 B w e = displacement B w (firstOccurrence E e) := rfl

/-- The face closure map, written as a sum of actual pair contributions. -/
def pairContribution (e : Fin E.m) (v : Vec2) (f : Fin 2) : Vec2 :=
  (if faceOf E (firstOccurrence E e)=f then v else 0) -
  (if faceOf E (secondOccurrence E e)=f then (B.pairLinear e).val *ᵥ v else 0)

theorem d1_apply (v : PairVectors E.m) (f : Fin 2) :
    d1 B v f = ∑ e : Fin E.m, pairContribution B e (v e) f := by
  classical
  unfold d1
  change ((∑ e : Fin E.m,
    ((if faceIndex (E.leaf (E.pairCount.symm (e,false))).val.1=f
      then (LinearMap.proj e : PairVectors E.m →ₗ[ℝ] Vec2) else 0) -
      (if faceIndex (E.leaf (E.pairCount.symm (e,true))).val.1=f
      then (B.pairLinear e).val.mulVecLin.comp
        (LinearMap.proj e : PairVectors E.m →ₗ[ℝ] Vec2) else 0))) v) = _
  simp only [LinearMap.sum_apply,LinearMap.sub_apply]
  apply Finset.sum_congr rfl
  intro e _
  unfold pairContribution faceOf firstOccurrence secondOccurrence
  split_ifs <;> rfl

/-- The sum of potential differences vanishes on each face, because its
successor permutation preserves that face. -/
theorem face_sum_displacement (w : Potentials Q.c) (f : Fin 2) :
    (∑ i : Fin (2*E.m), if faceOf E i=f then displacement B w i else 0)=0 := by
  classical
  let g : Fin (2*E.m) → Vec2 := fun i =>
    if faceOf E i=f then potentialAt B w i else 0
  calc
    _ = ∑ i : Fin (2*E.m), (g (E.next i)-g i) := by
      apply Finset.sum_congr rfl
      intro i _
      dsimp only [g]
      rw [faceOf_next]
      split_ifs
      · rfl
      · simp
    _ = 0 := by
      rw [Finset.sum_sub_distrib,Equiv.sum_comp E.next g,sub_self]

set_option maxHeartbeats 2000000 in
/-- The actual maps form a complex. Frame compatibility and the two face
cycles suffice; no rank, dimension or angle assumption is needed. -/
theorem vector_zeroComposite : (d1 B).comp (d0 B)=0 := by
  apply LinearMap.ext
  intro w
  funext f
  change d1 B (d0 B w) f=0
  rw [d1_apply]
  calc
    _ = ∑ e : Fin E.m,
        ((if faceOf E (firstOccurrence E e)=f then
            displacement B w (firstOccurrence E e) else 0) +
         (if faceOf E (secondOccurrence E e)=f then
            displacement B w (secondOccurrence E e) else 0)) := by
      apply Finset.sum_congr rfl
      intro e _
      rw [d0_apply,displacement_second B w e]
      unfold pairContribution
      split_ifs <;> abel
    _ = ∑ i : Fin (2*E.m), if faceOf E i=f then displacement B w i else 0 :=
      (sum_two_occurrences E.pairCount
         (fun i => if faceOf E i=f then displacement B w i else 0)).symm
    _ = 0 := face_sum_displacement B w f

theorem occurrence_cases (E : ExteriorData S) (i : Fin (2*E.m)) :
    (∃ e, i=firstOccurrence E e) ∨ (∃ e, i=secondOccurrence E e) := by
  cases h : E.pairCount i with
  | mk e b =>
    cases b
    · exact Or.inl ⟨e,E.pairCount.injective (by simpa [firstOccurrence] using h)⟩
    · exact Or.inr ⟨e,E.pairCount.injective (by simpa [secondOccurrence] using h)⟩

theorem cross_pair_exists (E : ExteriorData S) :
    ∃ e : Fin E.m, faceOf E (firstOccurrence E e)≠faceOf E (secondOccurrence E e) := by
  obtain ⟨i,hi⟩ := E.cross
  have hn : faceOf E i≠faceOf E (E.mate i) := by
    intro h
    apply hi
    exact (E.placementExact i).symm.trans
      ((faceIndex_injective h).trans (E.placementExact (E.mate i)))
  rcases occurrence_cases E i with ⟨e,rfl⟩|⟨e,rfl⟩
  · rw [mate_firstOccurrence] at hn
    exact ⟨e,hn⟩
  · rw [mate_secondOccurrence] at hn
    exact ⟨e,Ne.symm hn⟩

/-- Zero pair differences imply constant potential coordinates on each
actual exterior face. -/
theorem potential_constant_of_kernel (w : Potentials Q.c) (hw : d0 B w=0)
    (i j : Fin (2*E.m)) (hij : faceOf E i=faceOf E j) :
    potentialAt B w i=potentialAt B w j := by
  have hf (e : Fin E.m) : displacement B w (firstOccurrence E e)=0 :=
    (d0_apply B w e).symm.trans (congrFun hw e)
  have hs (i : Fin (2*E.m)) : displacement B w i=0 := by
    rcases occurrence_cases E i with ⟨e,rfl⟩|⟨e,rfl⟩
    · exact hf e
    · rw [displacement_second B w e,hf e,Matrix.mulVec_zero,neg_zero]
  have hstep (i : Fin (2*E.m)) :
      potentialAt B w (E.next i)=potentialAt B w i := sub_eq_zero.mp (hs i)
  have hp := E.twoCycles i j (faceIndex_injective hij)
  have hpath : ∀ k, Relation.ReflTransGen (fun a b => E.next a=b) i k →
      potentialAt B w i=potentialAt B w k := by
    intro k hk
    induction hk with
    | refl => rfl
    | tail _ h ih =>
      rw [← h,hstep]
      exact ih
  exact hpath j hp

/-- One source-source pair with no nonzero fixed vector kills the source
constant; any actual cross pair then kills the target constant. -/
theorem vector_d0_injective (eT : Fin E.m)
    (ht0 : faceOf E (firstOccurrence E eT)=0)
    (ht1 : faceOf E (secondOccurrence E eT)=0)
    (hfixed : ∀ v : Vec2, (B.pairLinear eT).val *ᵥ v=v → v=0) :
    Function.Injective (d0 B) := by
  have hker (w : Potentials Q.c) (hw : d0 B w=0) : w=0 := by
    have hc := potential_constant_of_kernel B w hw
    have hT : potentialAt B w (firstOccurrence E eT)=0 := by
      apply hfixed
      exact (potential_secondEnd B w eT).symm.trans
        (hc _ _ (by rw [faceOf_next,ht1,ht0]))
    have hz0 (i : Fin (2*E.m)) (h : faceOf E i=0) :
        potentialAt B w i=0 :=
      (hc _ _ (h.trans ht0.symm)).trans hT
    obtain ⟨eX,hX⟩ := cross_pair_exists E
    have hz (i : Fin (2*E.m)) : potentialAt B w i=0 := by
      by_cases hi : faceOf E i=0
      · exact hz0 i hi
      · by_cases hX0 : faceOf E (firstOccurrence E eX)=0
        · have hX1 : faceOf E (secondOccurrence E eX)=faceOf E i := by
            have hn : faceOf E (secondOccurrence E eX)≠0 := by
              intro h
              exact hX (hX0.trans h.symm)
            apply Fin.ext
            have h1 := Fin.isLt (faceOf E (secondOccurrence E eX))
            have h2 := Fin.isLt (faceOf E i)
            have hn' : (faceOf E (secondOccurrence E eX)).val≠0 :=
              fun h => hn (Fin.ext h)
            have hi' : (faceOf E i).val≠0 := fun h => hi (Fin.ext h)
            omega
          have hZ := potential_secondEnd B w eX
          rw [hz0 _ hX0,Matrix.mulVec_zero] at hZ
          exact (hc i _ (by rw [faceOf_next,hX1])).trans hZ
        · have hX1 : faceOf E (secondOccurrence E eX)=0 := by
            have h0 : (faceOf E (firstOccurrence E eX)).val≠0 :=
              fun h => hX0 (Fin.ext h)
            have hb := Fin.isLt (faceOf E (firstOccurrence E eX))
            have hc' := Fin.isLt (faceOf E (secondOccurrence E eX))
            have hn : (faceOf E (firstOccurrence E eX)).val≠
                (faceOf E (secondOccurrence E eX)).val := fun h => hX (Fin.ext h)
            apply Fin.ext
            omega
          have hp := potential_secondEnd B w eX
          rw [hz0 _ (by rw [faceOf_next,hX1])] at hp
          have hZ : potentialAt B w (firstOccurrence E eX)=0 :=
            unit_mulVec_injective _ (hp.symm.trans (Matrix.mulVec_zero _).symm)
          have heq : faceOf E i=faceOf E (firstOccurrence E eX) := by
            apply Fin.ext
            have h1 := Fin.isLt (faceOf E i)
            have h2 := Fin.isLt (faceOf E (firstOccurrence E eX))
            have hi' : (faceOf E i).val≠0 := fun h => hi (Fin.ext h)
            have hx' : (faceOf E (firstOccurrence E eX)).val≠0 :=
              fun h => hX0 (Fin.ext h)
            omega
          exact (hc _ _ heq).trans hZ
    funext q
    obtain ⟨i,hi⟩ := Q.onto q
    have hp := hz i
    unfold potentialAt at hp
    rw [hi] at hp
    exact unit_mulVec_injective _ (hp.trans (Matrix.mulVec_zero _).symm)
  intro x y he
  have hz : d0 B (x-y)=0 := by rw [map_sub,he,sub_self]
  exact sub_eq_zero.mp (hker _ hz)

end Frames
end CurvedDudeney.Epsilon
