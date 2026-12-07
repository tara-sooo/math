import CurvedDudeney.Delta.EnumerationFree.NBoundary

set_option autoImplicit false
noncomputable section
namespace CurvedDudeney.Delta
open EnumerationFree
open scoped Classical

section ReverseWord
variable {D : Three} {G : RetainedDiagram D} {O : Overlap G}

/-- The word of a single congruence crossing changes to its inverse
on the opposite occurrence. Ordinary switches contribute no word. -/
def crossingWord (e : Occurrence G) : Word :=
  if e.1=.source then ownerWord (G.owner e.2)
  else (ownerWord (G.owner e.2))⁻¹

theorem crossingWord_reverse (e : Occurrence G) :
    crossingWord (congruent e)=(crossingWord e)⁻¹ := by
  rcases e with ⟨c,i⟩
  cases c <;> simp [crossingWord,congruent,Placement.other]

theorem pathWord_step (P : EdgePath O) (n : ℕ) :
    pathWord P (n+1)=
      if n%2=0 then crossingWord (P.edge n)*pathWord P n else pathWord P n := rfl

/-- Reversing an odd alternating path reverses every word prefix. -/
theorem pathWord_reverse_prefix (P R : EdgePath O)
    (hlen : R.length=P.length)
    (hedge : ∀ j≤P.length, R.edge j=P.edge (P.length-j))
    (j : ℕ) (hj : j≤P.length) :
    pathWord R j=pathWord P (P.length-j)*(pathWord P P.length)⁻¹ := by
  have ho := P.oddLength
  induction j with
  | zero => simp [pathWord]
  | succ j ih =>
    let k := P.length-(j+1)
    have hk : k<P.length := by dsimp [k]; omega
    have he : k+1=P.length-j := by dsimp [k]; omega
    have hp : k%2=j%2 := by dsimp [k]; omega
    have hr : R.edge j=P.edge (k+1) := by rw [hedge j (by omega),he]
    have hrec := pathWord_step P k
    rw [pathWord_step,ih (by omega),hr,← he]
    change (if j%2=0 then _ else _) = pathWord P k*(pathWord P P.length)⁻¹
    by_cases h : j%2=0
    · have h0 : k%2=0 := hp.trans h
      rw [if_pos h, P.step k hk,if_pos h0,crossingWord_reverse]
      rw [if_pos h0] at hrec
      rw [hrec]
      group
    · have h0 : k%2≠0 := by omega
      rw [if_neg h]
      rw [if_neg h0] at hrec
      rw [hrec]

end ReverseWord

section Actual
variable {D : Three} {I : Incidence D} {F : Skeleton I}
  {W : WholeArcPartition F} {S : SynchronizedIncidence W} (E : ExteriorData S)

theorem returnWord_mate (i : Fin (2*E.m)) :
    returnWord E (E.mate i)=(returnWord E i)⁻¹ := by
  let P := syncPath S (E.leaf i)
  let R := syncPath S (E.leaf (E.mate i))
  have hl : R.length=P.length := by
    change (occurrencePath S.overlap (E.leaf (E.mate i))).length=
      (occurrencePath S.overlap (E.leaf i)).length
    have h : E.leaf (E.mate i)=occurrencePartner S.overlap (E.leaf i) := E.mateExact i
    rw [h]
    exact occurrencePath_length_partner S.overlap (E.leaf i)
  have he (j : ℕ) (hj : j≤P.length) : R.edge j=P.edge (P.length-j) := by
    have ht : (E.leaf (E.mate i)).val=P.edge P.length :=
      (congrArg Subtype.val (E.mateExact i)).trans
        (occurrencePath_finish S.overlap (E.leaf i)).symm
    change alternatingWalk congruent S.overlap.twin (E.leaf (E.mate i)).val j =
      alternatingWalk congruent S.overlap.twin (E.leaf i).val (P.length-j)
    rw [ht]
    exact alternatingWalk_reverse congruent S.overlap.twin congruent_involutive
      S.overlap.involution (E.leaf i).val P.length P.oddLength j hj
  have h := pathWord_reverse_prefix P R hl he P.length (le_refl _)
  change pathWord R R.length=(pathWord P P.length)⁻¹
  rw [hl,h,Nat.sub_self]
  simp [pathWord]

/-- A reference cross path identifies the two cap frames. The ambient
loop word associated with any band is its actual return word closed
using that same reference path. -/
def capWord (a : Fin (2*E.m)) (c : Placement) : Word :=
  if c=.source then 1 else returnWord E a

def alignedReturnWord (a i : Fin (2*E.m)) : Word :=
  (capWord E a (E.leaf (E.mate i)).val.1)⁻¹*
    returnWord E i*capWord E a (E.leaf i).val.1

theorem alignedReturnWord_mate (a i : Fin (2*E.m)) :
    alignedReturnWord E a (E.mate i)=(alignedReturnWord E a i)⁻¹ := by
  unfold alignedReturnWord
  rw [E.mate_involutive,returnWord_mate]
  group

theorem alignedReturnWord_reference (a : Fin (2*E.m))
    (ha : E.onSource a ∧ ¬ E.onSource (E.mate a)) :
    alignedReturnWord E a a=1 := by
  change (E.leaf a).val.1=.source at ha
  unfold alignedReturnWord capWord
  rw [if_pos ha.1,if_neg ha.2]
  group

def capAlignment (a : Fin (2*E.m)) (c : Placement) : Plane ≃ᵢ Plane :=
  if c=.source then IsometryEquiv.refl Plane else (actualReturnMotion E a).symm

def actualAlignedMotion (a i : Fin (2*E.m)) : Plane ≃ᵢ Plane :=
  (((capAlignment E a (E.leaf i).val.1).symm).trans (actualReturnMotion E i)).trans
    (capAlignment E a (E.leaf (E.mate i)).val.1)

theorem capWord_gauge (a : Fin (2*E.m))
    (ha : E.onSource a ∧ ¬ E.onSource (E.mate a)) (c : Placement) :
    relativeLinear D (capWord E a c)=
      (placementGauge D c)⁻¹*motionUnit (capAlignment E a c).symm := by
  have hs : (E.leaf a).val.1=.source := ha.1
  have ht : (E.leaf (E.mate a)).val.1=.target := by
    have hn := ha.2
    unfold ExteriorData.onSource at hn
    cases h : (E.leaf (E.mate a)).val.1
    · exact (hn h).elim
    · rfl
  cases c
  · simp [capWord,capAlignment,placementGauge,motionUnit_refl]
  · have hg := returnWord_gauge E a
    rw [hs,ht] at hg
    simpa [capWord,capAlignment,placementGauge] using hg

/-- The actual aligned return is exactly the free-group word image,
in either placement and for every pair, with no angle assumption. -/
theorem alignedReturnWord_exact (a i : Fin (2*E.m))
    (ha : E.onSource a ∧ ¬ E.onSource (E.mate a)) :
    relativeLinear D (alignedReturnWord E a i)=motionUnit (actualAlignedMotion E a i) := by
  unfold alignedReturnWord actualAlignedMotion
  rw [map_mul,map_mul,map_inv,capWord_gauge E a ha,capWord_gauge E a ha,
    returnWord_gauge,motionUnit_trans,motionUnit_trans,motionUnit_symm,
    motionUnit_symm]
  group

/-- The homomorphism from N's own free group to the ambient theta
group is defined by actual reference-closed band paths. -/
def nEvaluation (a : Fin (2*E.m)) : NWord E a →* Word :=
  FreeGroup.lift (fun j : NGenerator E a =>
    alignedReturnWord E a (E.pairCount.symm (j.val,false)))

theorem nEvaluation_letter (a i : Fin (2*E.m))
    (ha : E.onSource a ∧ ¬ E.onSource (E.mate a)) :
    nEvaluation E a (nBandLetter E a i)=alignedReturnWord E a i := by
  let k := (E.pairCount i).1
  let t := E.pairCount.symm (k,false)
  have ht : E.pairCount t=(k,false) := E.pairCount.apply_symm_apply _
  have hrep : i=t ∨ i=E.mate t := by
    cases hb : (E.pairCount i).2
    · left
      apply E.pairCount.injective
      rw [ht]
      exact Prod.ext rfl hb
    · right
      apply E.pairCount.injective
      rw [E.pairCountExact,ht]
      exact Prod.ext rfl hb
  have hbase : nEvaluation E a (nBandLetter E a t)=alignedReturnWord E a t := by
    unfold nBandLetter nGeneratorWord
    rw [ht]
    simp only [Bool.false_eq_true,if_false]
    split
    · rename_i hk
      have hpair : (E.pairCount t).1=(E.pairCount a).1 := by rw [ht]; exact hk
      have hta : t=a ∨ t=E.mate a := by
        cases hb : (E.pairCount a).2
        · left
          apply E.pairCount.injective
          exact Prod.ext hpair (by rw [ht]; exact hb.symm)
        · right
          apply E.pairCount.injective
          rw [E.pairCountExact]
          exact Prod.ext hpair (by rw [ht,hb]; rfl)
      rcases hta with rfl | hta
      · rw [map_one,alignedReturnWord_reference E a ha]
      · rw [hta,alignedReturnWord_mate,alignedReturnWord_reference E a ha,inv_one,map_one]
    · rename_i hk
      rw [nEvaluation,FreeGroup.lift_apply_of]
      rfl
  rcases hrep with rfl | hi
  · exact hbase
  · rw [hi,nBandLetter_mate,map_inv,hbase,alignedReturnWord_mate]

/-- The actual motion product in traversal order. The reverse list is
used on the word side because multiplication acts rightmost first. -/
def alignedCircuitMotion (a : Fin (2*E.m)) :
    List (Fin (2*E.m) × Bool) → LinearGroup
  | [] => 1
  | i::l => alignedCircuitMotion a l * motionUnit (actualAlignedMotion E a i.1)

theorem alignedCircuitWord_exact (a : Fin (2*E.m))
    (ha : E.onSource a ∧ ¬ E.onSource (E.mate a))
    (l : List (Fin (2*E.m) × Bool)) :
    relativeLinear D ((l.reverse.map (fun f => alignedReturnWord E a f.1)).prod)=
      alignedCircuitMotion E a l := by
  induction l with
  | nil => simp [alignedCircuitMotion]
  | cons i l ih =>
    rw [List.reverse_cons,List.map_append,List.prod_append,map_mul,ih]
    simp [alignedCircuitMotion,alignedReturnWord_exact E a i.1 ha]

theorem nCircuit_evaluation (a : Fin (2*E.m))
    (ha : E.onSource a ∧ ¬ E.onSource (E.mate a))
    (l : List (Fin (2*E.m) × Bool)) :
    nEvaluation E a ((l.reverse.map (fun f => nBandLetter E a f.1)).prod)=
      (l.reverse.map (fun f => alignedReturnWord E a f.1)).prod := by
  induction l with
  | nil => simp
  | cons i l ih =>
    simp only [List.reverse_cons,List.map_append,List.prod_append,List.map_cons,
      List.map_nil,List.prod_cons,List.prod_nil,mul_one,map_mul,ih,
      nEvaluation_letter E a i.1 ha]

/-- The linear image of the N word equals the product of actual
aligned motion matrices along the same list of flags. -/
theorem nCircuit_motion (a : Fin (2*E.m))
    (ha : E.onSource a ∧ ¬ E.onSource (E.mate a))
    (l : List (Fin (2*E.m) × Bool)) :
    relativeLinear D (nEvaluation E a ((l.reverse.map (fun f => nBandLetter E a f.1)).prod))=
      alignedCircuitMotion E a l := by
  rw [nCircuit_evaluation E a ha,alignedCircuitWord_exact E a ha]

end Actual
end CurvedDudeney.Delta
