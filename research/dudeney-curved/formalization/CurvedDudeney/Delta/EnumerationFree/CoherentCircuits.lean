import CurvedDudeney.Delta.EnumerationFree.ReturnTransport

set_option autoImplicit false
noncomputable section
namespace CurvedDudeney.Delta
open EnumerationFree
open scoped Classical BigOperators

section FiniteCircuit
variable {X : Type} [Fintype X] (p : Equiv.Perm X) (x : X)

/-- Least positive return time of the actual permutation. -/
def boundaryPeriod : ℕ :=
  Nat.find (iterateMap_periodic p p.injective x)

theorem boundaryPeriod_spec :
    0<boundaryPeriod p x ∧ iterateMap p (boundaryPeriod p x) x=x :=
  Nat.find_spec (iterateMap_periodic p p.injective x)

theorem boundaryPeriod_min (n : ℕ) (hn : 0<n) (he : iterateMap p n x=x) :
    boundaryPeriod p x≤n :=
  Nat.find_min' (iterateMap_periodic p p.injective x) ⟨hn,he⟩

theorem boundaryIndex_injective :
    Function.Injective (fun i : Fin (boundaryPeriod p x) => iterateMap p i.val x) := by
  intro i j h
  apply Fin.ext
  by_contra hn
  have no_lt (a b : Fin (boundaryPeriod p x)) (hab : a.val<b.val)
      (he : iterateMap p a.val x=iterateMap p b.val x) : False := by
    have ht : a.val+(b.val-a.val)=b.val := by omega
    have hh : iterateMap p (b.val-a.val) x=x := by
      apply iterateMap_injective p p.injective a.val
      rw [← iterateMap_add,ht,he]
    have hm := boundaryPeriod_min p x (b.val-a.val) (by omega) hh
    have hb := b.isLt
    omega
  rcases lt_or_gt_of_ne hn with hlt | hgt
  · exact no_lt i j hlt h
  · exact no_lt j i hgt h.symm

theorem boundaryIndex_surj (n : ℕ) :
    ∃ i : Fin (boundaryPeriod p x), iterateMap p i.val x=iterateMap p n x := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n<boundaryPeriod p x
    · exact ⟨⟨n,hn⟩,rfl⟩
    · have hp := (boundaryPeriod_spec p x).1
      have hret := (boundaryPeriod_spec p x).2
      obtain ⟨i,hi⟩ := ih (n-boundaryPeriod p x) (by omega)
      refine ⟨i,hi.trans ?_⟩
      have he : n-boundaryPeriod p x+boundaryPeriod p x=n := by omega
      calc
        _ = iterateMap p (n-boundaryPeriod p x) (iterateMap p (boundaryPeriod p x) x) :=
          congrArg (iterateMap p (n-boundaryPeriod p x)) hret.symm
        _ = iterateMap p (n-boundaryPeriod p x+boundaryPeriod p x) x :=
          (iterateMap_add p _ _ _).symm
        _ = _ := by rw [he]

def boundaryList : List X :=
  List.ofFn (fun i : Fin (boundaryPeriod p x) => iterateMap p i.val x)

theorem boundaryList_nodup : (boundaryList p x).Nodup :=
  List.nodup_ofFn_ofInjective (boundaryIndex_injective p x)

theorem boundaryList_nonempty : boundaryList p x ≠ [] := by
  intro h
  have hlen := congrArg List.length h
  simp [boundaryList] at hlen
  have hp := (boundaryPeriod_spec p x).1
  omega

theorem boundaryList_exact (y : X) :
    y∈boundaryList p x ↔ Relation.ReflTransGen (fun a b => p a=b) x y := by
  constructor
  · intro h
    obtain ⟨i,hi⟩ := List.mem_ofFn.mp h
    exact hi ▸ iterate_relation_path p x i.val
  · intro h
    obtain ⟨n,hn⟩ := boundary_path_iterate h
    obtain ⟨i,hi⟩ := boundaryIndex_surj p x n
    exact List.mem_ofFn.mpr ⟨i,hi.trans hn⟩

/-- The last entry returns to the first; every other entry advances
by exactly the actual permutation. -/
theorem boundaryIndex_next (i : Fin (boundaryPeriod p x)) :
    p (iterateMap p i.val x)=
      iterateMap p ((i.val+1)%boundaryPeriod p x) x := by
  change iterateMap p (i.val+1) x=_
  by_cases h : i.val+1<boundaryPeriod p x
  · rw [Nat.mod_eq_of_lt h]
  · have he : i.val+1=boundaryPeriod p x := by have hi := i.isLt; omega
    rw [he,Nat.mod_self]
    exact (boundaryPeriod_spec p x).2

end FiniteCircuit

section ActualCircuit
variable {D : Three} {I : Incidence D} {F : Skeleton I}
  {W : WholeArcPartition F} {S : SynchronizedIncidence W} (E : ExteriorData S)

def coherentRepresentative (q : Fin (actualEndpointQuotient E).count) : Fin (2*E.m) :=
  Classical.choose ((actualEndpointQuotient E).onto q)

theorem coherentRepresentative_exact (q : Fin (actualEndpointQuotient E).count) :
    (actualEndpointQuotient E).index (coherentRepresentative E q)=q :=
  Classical.choose_spec ((actualEndpointQuotient E).onto q)

def coherentCircuit (q : Fin (actualEndpointQuotient E).count) : List (Fin (2*E.m)) :=
  boundaryList (coherentPerm E) (coherentRepresentative E q)

theorem coherentCircuit_nodup (q : Fin (actualEndpointQuotient E).count) :
    (coherentCircuit E q).Nodup :=
  boundaryList_nodup _ _

theorem coherentCircuit_nonempty (q : Fin (actualEndpointQuotient E).count) :
    coherentCircuit E q≠[] := boundaryList_nonempty _ _

theorem coherentCircuit_exact (h : ∀ i, E.reverseEnds i=true)
    (q : Fin (actualEndpointQuotient E).count) (i : Fin (2*E.m)) :
    i∈coherentCircuit E q ↔ (actualEndpointQuotient E).index i=q := by
  unfold coherentCircuit
  rw [boundaryList_exact,← coherentPerm_exact E h,coherentRepresentative_exact]
  exact eq_comm

/-- A based, reference-contracted N word read once around the actual
coherent orbit, with the product order of the motion representation. -/
def coherentNWord (a : Fin (2*E.m)) (q : Fin (actualEndpointQuotient E).count) :
    NWord E a :=
  ((coherentCircuit E q).reverse.map (nBandLetter E a)).prod

theorem coherentNWord_ab (h : ∀ i, E.reverseEnds i=true)
    (a : Fin (2*E.m)) (q : Fin (actualEndpointQuotient E).count) :
    Abelianization.of (coherentNWord E a q)=nBoundaryAb E a q := by
  classical
  have he : (coherentCircuit E q).toFinset =
      Finset.univ.filter (fun i => (actualEndpointQuotient E).index i=q) := by
    ext i
    simp [coherentCircuit_exact E h q i]
  unfold coherentNWord nBoundaryAb
  rw [map_list_prod, List.map_map, ← List.map_reverse, List.prod_reverse, ← he]
  exact (List.prod_toFinset _ (coherentCircuit_nodup E q)).symm

/-- The total actual circuit word is trivial in N's own abelianization.
The word inside N is not asserted to be trivial. -/
theorem coherentNWord_product_ab (h : ∀ i, E.reverseEnds i=true)
    (a : Fin (2*E.m)) :
    (∏ q : Fin (actualEndpointQuotient E).count,
      Abelianization.of (coherentNWord E a q))=1 := by
  simp only [coherentNWord_ab E h a,nBoundaryAb_product]

end ActualCircuit

section Frames
variable {D : Three} {I : Incidence D} {F : Skeleton I}
  {W : WholeArcPartition F} {S : SynchronizedIncidence W} (E : ExteriorData S)

/-- Actual vertex coordinates in the same aligned cap frames used
by alignedReturnWord_exact. -/
def alignedVertex (a i : Fin (2*E.m)) : Plane :=
  capAlignment E a (E.leaf i).val.1 (E.vertex i)

theorem alignedMotion_vertex (a i : Fin (2*E.m)) (b : Bool) :
    actualAlignedMotion E a i (alignedVertex E a (if b then E.next i else i)) =
      alignedVertex E a (E.partnerVertex i b) := by
  have hs : (E.leaf (if b then E.next i else i)).val.1=(E.leaf i).val.1 := by
    cases b
    · rfl
    · exact E.nextPlacement i
  have ht : (E.leaf (E.partnerVertex i b)).val.1=(E.leaf (E.mate i)).val.1 := by
    unfold ExteriorData.partnerVertex
    split
    · exact E.nextPlacement _
    · rfl
  unfold actualAlignedMotion alignedVertex
  rw [hs,ht]
  change capAlignment E a (E.leaf (E.mate i)).val.1
    (actualReturnMotion E i ((capAlignment E a (E.leaf i).val.1).symm
      (capAlignment E a (E.leaf i).val.1 (E.vertex (if b then E.next i else i)))))=_
  rw [IsometryEquiv.symm_apply_apply]
  exact congrArg (capAlignment E a (E.leaf (E.mate i)).val.1) (E.transportEndpoints i b)

def coherentPrefixWord (a : Fin (2*E.m)) (q : Fin (actualEndpointQuotient E).count)
    (n : ℕ) : NWord E a :=
  (List.ofFn (fun j : Fin n =>
    nBandLetter E a (iterateMap (coherentPerm E) j.val (coherentRepresentative E q)))).reverse.prod

theorem coherentPrefixWord_succ (a : Fin (2*E.m)) (q : Fin (actualEndpointQuotient E).count)
    (n : ℕ) :
    coherentPrefixWord E a q (n+1)=
      nBandLetter E a (iterateMap (coherentPerm E) n (coherentRepresentative E q))*
        coherentPrefixWord E a q n := by
  unfold coherentPrefixWord
  rw [List.ofFn_succ']
  simp [List.concat_eq_append]

theorem coherentPrefixWord_period (a : Fin (2*E.m)) (q : Fin (actualEndpointQuotient E).count) :
    coherentPrefixWord E a q (boundaryPeriod (coherentPerm E) (coherentRepresentative E q))=
      coherentNWord E a q := by
  unfold coherentPrefixWord coherentNWord coherentCircuit boundaryList
  rw [← List.map_reverse,List.map_ofFn]
  rfl

/-- The linear frame at a vertex in its actual coherent boundary orbit
is the image of the reference-contracted prefix word. -/
def coherentFrame (a : Fin (2*E.m)) (q : Fin (actualEndpointQuotient E).count)
    (n : ℕ) : LinearGroup :=
  relativeLinear D (nEvaluation E a (coherentPrefixWord E a q n))

theorem coherentFrame_step (a : Fin (2*E.m))
    (ha : E.onSource a ∧ ¬ E.onSource (E.mate a))
    (q : Fin (actualEndpointQuotient E).count)
    (hidentity : relativeLinear D (nEvaluation E a (coherentNWord E a q))=1)
    (j : Fin (boundaryPeriod (coherentPerm E) (coherentRepresentative E q))) :
    coherentFrame E a q ((j.val+1)%boundaryPeriod (coherentPerm E) (coherentRepresentative E q)) =
      motionUnit (actualAlignedMotion E a
        (iterateMap (coherentPerm E) j.val (coherentRepresentative E q))) *
        coherentFrame E a q j.val := by
  let p := boundaryPeriod (coherentPerm E) (coherentRepresentative E q)
  have hs : coherentFrame E a q (j.val+1)=
      motionUnit (actualAlignedMotion E a
        (iterateMap (coherentPerm E) j.val (coherentRepresentative E q))) *
        coherentFrame E a q j.val := by
    unfold coherentFrame
    rw [coherentPrefixWord_succ,map_mul,map_mul,nEvaluation_letter E a _ ha,
      alignedReturnWord_exact E a _ ha]
  change coherentFrame E a q ((j.val+1)%p)=_
  by_cases h : j.val+1<p
  · rw [Nat.mod_eq_of_lt h]
    exact hs
  · have hj : j.val<p := j.isLt
    have he : j.val+1=p := by omega
    rw [he,Nat.mod_self]
    have hz : coherentFrame E a q 0=1 := by simp [coherentFrame,coherentPrefixWord]
    have hp : coherentFrame E a q p=1 := by
      unfold coherentFrame p
      rw [coherentPrefixWord_period,hidentity]
    rw [he,hp] at hs
    rw [hz]
    exact hs

end Frames

section CommutingImage
variable {J G : Type} [Group G] (f : FreeGroup J →* G)

/-- Generator-wise commutation extends to every pair of words, even
when the ambient group is not abelian. -/
theorem freeGroup_image_commute
    (h : ∀ i j, Commute (f (FreeGroup.of i)) (f (FreeGroup.of j)))
    (u v : FreeGroup J) : Commute (f u) (f v) := by
  have hg (i : J) (w : FreeGroup J) : Commute (f (FreeGroup.of i)) (f w) := by
    refine FreeGroup.induction_on w ?_ ?_ ?_ ?_
    · rw [map_one]
      exact Commute.one_right _
    · exact h i
    · intro j hj
      rw [map_inv]
      exact hj.inv_right
    · intro w z hw hz
      rw [map_mul]
      exact hw.mul_right hz
  refine FreeGroup.induction_on u ?_ ?_ ?_ ?_
  · rw [map_one]
    exact Commute.one_left _
  · intro i
    exact hg i v
  · intro i hi
    rw [map_inv]
    exact hi.inv_left
  · intro w z hw hz
    rw [map_mul]
    exact hw.mul_left hz

/-- A homomorphism with commuting generator images kills the kernel
of the abelianization of its own source free group. -/
theorem freeGroup_ab_one_image
    (h : ∀ i j, Commute (f (FreeGroup.of i)) (f (FreeGroup.of j)))
    (w : FreeGroup J) (hw : Abelianization.of w=1) : f w=1 := by
  have hker : commutator (FreeGroup J) ≤ f.ker := by
    rw [commutator_eq_closure,Subgroup.closure_le]
    rintro x ⟨u,v,rfl⟩
    rw [MonoidHom.mem_ker,commutatorElement_def]
    simp only [map_mul,map_inv]
    have he := (freeGroup_image_commute f h u v).eq
    rw [he]
    group
  have hw' : w∈commutator (FreeGroup J) := by
    rw [← Abelianization.ker_of]
    exact hw
  exact hker hw'

end CommutingImage
end CurvedDudeney.Delta
