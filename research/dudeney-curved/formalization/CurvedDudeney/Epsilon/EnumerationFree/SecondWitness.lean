import CurvedDudeney.Epsilon.EnumerationFree.SecondDecode

set_option autoImplicit false
noncomputable section
namespace CurvedDudeney.Epsilon
open EnumerationFree
open scoped BigOperators Matrix Classical

section PairPartition
variable {D : Three} {I : Incidence D} {F : Skeleton I}
  {W : WholeArcPartition F} {S : SynchronizedIncidence W}
  (E : ExteriorData S)

theorem pairOccurrenceList_perm :
    ((List.finRange E.m).map (firstOccurrence E)++
      (List.finRange E.m).map (secondOccurrence E)).Perm
        (List.finRange (2*E.m)) := by
  classical
  have hfirst : Function.Injective (firstOccurrence E) := by
    intro a b h
    have he := congrArg E.pairCount h
    simpa [firstOccurrence] using he
  have hsecond : Function.Injective (secondOccurrence E) := by
    intro a b h
    have he := congrArg E.pairCount h
    simpa [secondOccurrence] using he
  have hd : List.Disjoint ((List.finRange E.m).map (firstOccurrence E))
      ((List.finRange E.m).map (secondOccurrence E)) := by
    intro i hi hj
    obtain ⟨a,_,ha⟩ := List.mem_map.mp hi
    obtain ⟨b,_,hb⟩ := List.mem_map.mp hj
    have he := congrArg E.pairCount (ha.trans hb.symm)
    simp [firstOccurrence,secondOccurrence] at he
  have hn := ((List.nodup_finRange E.m).map hfirst).append
    ((List.nodup_finRange E.m).map hsecond) hd
  apply (List.perm_ext_iff_of_nodup hn (List.nodup_finRange _)).2
  intro i
  constructor
  · intro _
    simp
  · intro _
    rcases occurrence_cases E i with ⟨e,rfl⟩|⟨e,rfl⟩
    · exact List.mem_append_left _ (List.mem_map.mpr ⟨e,by simp,rfl⟩)
    · exact List.mem_append_right _ (List.mem_map.mpr ⟨e,by simp,rfl⟩)

theorem sideOccurrenceList_perm :
    (join3List (fun i => E.sideOrder (sourceRow i))++
      join4List (fun i => E.sideOrder (targetRow i))).Perm
        (List.finRange (2*E.m)) := by
  have hf : List.finRange 7=[0,1,2,3,4,5,6] := by decide
  have hp := E.sidePerm
  rw [hf] at hp
  simpa [join3List,join4List,sourceRow,targetRow,List.append_assoc] using hp

end PairPartition

section Witness
variable {D : Three} {I : Incidence D} {F : Skeleton I}
  {W : WholeArcPartition F} {S : SynchronizedIncidence W}
  {E : ExteriorData S} {C : CornerComponents E} {Q : EndpointClasses C}
  {B : StripWords Q} (H : HolonomyData B)

def normalizedPairList (paths : ExteriorSidePaths E) (V : VectorFrames Q)
    (w : Potentials Q.c) (b : Bool) : List CoordEdge :=
  (List.finRange E.m).map fun e =>
    let i := E.pairCount.symm (e,b)
    (normalizedPoint paths V w i,normalizedPoint paths V w (E.next i))

theorem normalized_pair_lists_cancel (paths : ExteriorSidePaths E)
    (V : VectorFrames Q) (hd : ∀ e, (V.pairLinear e).val.det=1)
    (w : Potentials Q.c) :
    detSum (normalizedPairList paths V w true)=
      -detSum (normalizedPairList paths V w false) := by
  have he := normalized_det_zero paths V hd w
  rw [sum_two_occurrences E.pairCount
    (fun i => coordDet (normalizedPoint paths V w i)
      (normalizedPoint paths V w (E.next i))),Finset.sum_add_distrib] at he
  have h0 : detSum (normalizedPairList paths V w false)=
      ∑ e : Fin E.m, coordDet
        (normalizedPoint paths V w (firstOccurrence E e))
        (normalizedPoint paths V w (E.next (firstOccurrence E e))) := by
    simp only [normalizedPairList,detSum,List.map_map,Function.comp_def,
      firstOccurrence,finRange_sum_map]
  have h1 : detSum (normalizedPairList paths V w true)=
      ∑ e : Fin E.m, coordDet
        (normalizedPoint paths V w (secondOccurrence E e))
        (normalizedPoint paths V w (E.next (secondOccurrence E e))) := by
    simp only [normalizedPairList,detSum,List.map_map,Function.comp_def,
      secondOccurrence,finRange_sum_map]
  rw [h0,h1]
  change (∑ e : Fin E.m, coordDet
      (normalizedPoint paths V w (firstOccurrence E e))
      (normalizedPoint paths V w (E.next (firstOccurrence E e))))+
    (∑ e : Fin E.m, coordDet
      (normalizedPoint paths V w (secondOccurrence E e))
      (normalizedPoint paths V w (E.next (secondOccurrence E e))))=0 at he
  linarith only [he]

/-- Exact exterior partition of the normalized coordinates. The square
list is reversed to be positive in CollapsedSides, then flipped back for
the globally oriented pair comparison. Reordering a list is harmless;
multiplicities remain those of the actual occurrence bijection. -/
theorem normalized_sides_partition (P : PreservingData H) (A : EndpointCircuitSupply H)
    (T : DirectedTangents H) (h : IdentityHolonomy H) (paths : ExteriorSidePaths E)
    (x : Fin E.m → LengthField) (hx : sidePairMatrix E LengthField *ᵥ x=Ttotals LengthField)
    (w : Potentials Q.c) (hw : d0 (framesOfCircuit H P A h) w=signedPairVectors H T x) :
    (joinThree (normalizedSides H P A T h paths x hx w hw).T++
      (joinFour (normalizedSides H P A T h paths x hx w hw).S).map
        (fun e => (e.2,e.1))).Perm
      (normalizedPairList paths (framesOfCircuit H P A h) w false++
        normalizedPairList paths (framesOfCircuit H P A h) w true) := by
  let V := framesOfCircuit H P A h
  let p := normalizedPoint paths V w
  let f := fun i => (p i,p (E.next i))
  let L := normalizedSides H P A T h paths x hx w hw
  have hS (i : Fin 4) :
      ((L.S i).map (fun e => (e.2,e.1))).Perm ((E.sideOrder (targetRow i)).map f) := by
    change ((((E.sideOrder (targetRow i)).map f).reverse.map
      (fun e => (e.2,e.1))).map (fun e => (e.2,e.1))).Perm _
    rw [List.map_map]
    have he : (((E.sideOrder (targetRow i)).map f).reverse.map
        ((fun e : CoordEdge => (e.2,e.1)) ∘ (fun e : CoordEdge => (e.2,e.1))))=
        ((E.sideOrder (targetRow i)).map f).reverse := by
      simp [Function.comp_def]
    rw [he]
    exact List.reverse_perm _
  have hp := (sideOccurrenceList_perm E).trans (pairOccurrenceList_perm E).symm
  have hmap := hp.map f
  have ht := (((hS 0).append (hS 1)).append (hS 2)).append (hS 3)
  have hs : (joinThree L.T).Perm
      ((join3List fun i => E.sideOrder (sourceRow i)).map f) := by
    simp [joinThree,join3List,L,normalizedSides,collapsedSidesOfPaths,chainEdges,V,p,f]
  have ht' : ((joinFour L.S).map (fun e => (e.2,e.1))).Perm
      ((join4List fun i => E.sideOrder (targetRow i)).map f) := by
    simpa [joinFour,join4List,List.map_append,List.append_assoc] using ht
  have hall := (hs.append ht').trans (by simpa [List.map_append] using hmap)
  simpa [L,V,p,f,normalizedPairList,firstOccurrence,secondOccurrence,List.map_map,Function.comp_def]
    using hall

def secondWitnessOfPotentials (P : PreservingData H) (A : EndpointCircuitSupply H)
    (T : DirectedTangents H) (h : IdentityHolonomy H) (paths : ExteriorSidePaths E)
    (x : Fin E.m → LengthField) (hx : sidePairMatrix E LengthField *ᵥ x=Ttotals LengthField)
    (w : Potentials Q.c) (hw : d0 (framesOfCircuit H P A h) w=signedPairVectors H T x) :
    SecondAreaWitness where
  sides := normalizedSides H P A T h paths x hx w hw
  first := normalizedPairList paths (framesOfCircuit H P A h) w false
  second := normalizedPairList paths (framesOfCircuit H P A h) w true
  partition := normalized_sides_partition H P A T h paths x hx w hw
  cancellation := normalized_pair_lists_cancel paths _ (fun e => P.returnDet (firstOccurrence E e)) w

/-- Build the precise shared second encoding. The remaining hypotheses are
actual circuit products, physical directed tangents and actual side walks.
There is no additional assumption about the separated lengths or solutions. -/
def secondEncodingOfCircuit (P : PreservingData H) (A : EndpointCircuitSupply H)
    (T : DirectedTangents H) (h : IdentityHolonomy H) (paths : ExteriorSidePaths E) :
    SecondAreaEncoding Q := by
  let e := Classical.choose (source_pair_exists E)
  have h0 := (Classical.choose_spec (source_pair_exists E)).1
  have h1 := (Classical.choose_spec (source_pair_exists E)).2
  let V := framesOfCircuit H P A h
  have hf : ∀ v : Vec2, (V.pairLinear e).val *ᵥ v=v → v=0 :=
    source_return_fixed_zero H P T (firstOccurrence E e)
      ((faceOf_zero_iff E _).1 h0) (by rw [mate_firstOccurrence]; exact (faceOf_zero_iff E _).1 h1)
  exact {
    frames := V
    d0Injective := vector_d0_injective V e h0 h1 hf
    d1Surjective := vector_d1_surjective V e h0 h1 hf
    zeroComposite := vector_zeroComposite V
    actualSolves := sidePair_actual E LengthField
    vectors := signedPairVectors H T
    vectorsClosed := signed_vectors_closed H P A T h
    decode := fun x hx w hw => secondWitnessOfPotentials H P A T h paths x hx w hw
  }

theorem second_area_of_circuit (P : PreservingData H) (A : EndpointCircuitSupply H)
    (T : DirectedTangents H) (h : IdentityHolonomy H) (paths : ExteriorSidePaths E)
    (hc : Q.c+2=E.m) : False :=
  second_area_from_system hc (secondEncodingOfCircuit H P A T h paths)

end Witness
end CurvedDudeney.Epsilon
