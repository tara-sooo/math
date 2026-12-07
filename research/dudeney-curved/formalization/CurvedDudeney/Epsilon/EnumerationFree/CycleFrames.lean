import CurvedDudeney.Epsilon.EnumerationFree.Surjectivity
import CurvedDudeney.EnumerationFree.Endpoint

set_option autoImplicit false
noncomputable section
namespace CurvedDudeney.Epsilon
open EnumerationFree
open scoped BigOperators Matrix Classical

/-- A once-around indexing of the actual successor. The two inverse
equations forbid repetitions and omissions, unlike point-set coverage. -/
structure OnceAround {X Q : Type} (classOf : X → Q) (next : X → X) where
  size : Q → ℕ
  vertex : Q → ℕ → X
  index : X → ℕ
  indexLt : ∀ x, index x<size (classOf x)
  vertexClass : ∀ q n, n<size q → classOf (vertex q n)=q
  vertexIndex : ∀ q n, n<size q → index (vertex q n)=n
  indexVertex : ∀ x, vertex (classOf x) (index x)=x
  successor : ∀ q n, n<size q →
    next (vertex q n)=vertex q (if n+1<size q then n+1 else 0)

def transportPrefix {X G : Type} [Group G] (a : X → G)
    (vertex : ℕ → X) : ℕ → G
  | 0 => 1
  | n+1 => a (vertex n)*transportPrefix a vertex n

def cycleFrame {X Q G : Type} [Group G] {classOf : X → Q}
    {next : X → X} (O : OnceAround classOf next) (a : X → G) (x : X) : G :=
  transportPrefix a (O.vertex (classOf x)) (O.index x)

theorem cycleFrame_step {X Q G : Type} [Group G] {classOf : X → Q}
    {next : X → X} (O : OnceAround classOf next) (a : X → G)
    (hcycle : ∀ q, transportPrefix a (O.vertex q) (O.size q)=1)
    (x : X) : cycleFrame O a (next x)=a x*cycleFrame O a x := by
  classical
  let q := classOf x
  let n := O.index x
  have hn : n<O.size q := O.indexLt x
  have hx : O.vertex q n=x := O.indexVertex x
  have hs := O.successor q n hn
  rw [hx] at hs
  by_cases h : n+1<O.size q
  · rw [if_pos h] at hs
    have hc : classOf (next x)=q := by rw [hs]; exact O.vertexClass q (n+1) h
    have hi : O.index (next x)=n+1 := by rw [hs]; exact O.vertexIndex q (n+1) h
    unfold cycleFrame
    rw [hc,hi,transportPrefix,hx]
    rfl
  · rw [if_neg h] at hs
    have h0 : 0<O.size q := by omega
    have hc : classOf (next x)=q := by rw [hs]; exact O.vertexClass q 0 h0
    have hi : O.index (next x)=0 := by rw [hs]; exact O.vertexIndex q 0 h0
    have he : n+1=O.size q := by omega
    have hp := hcycle q
    rw [← he,transportPrefix,hx] at hp
    unfold cycleFrame
    rw [hc,hi,transportPrefix]
    exact hp.symm

section ActualFrames
variable {D : Three} {I : Incidence D} {F : Skeleton I}
  {W : WholeArcPartition F} {S : SynchronizedIncidence W}
  {E : ExteriorData S} {C : CornerComponents E} {Q : EndpointClasses C}
  {B : StripWords Q} (H : HolonomyData B)

def endpointSuccessor (E : ExteriorData S) (i : Fin (2*E.m)) : Fin (2*E.m) :=
  E.next (E.mate i)

/-- Precise missing return-word compatibility: the full ordered product is
a conjugate of the actual boundary word, with the alignment gauge included.
This is an explicit delta supply, not a claimed consequence of coverage. -/
structure EndpointCircuitSupply where
  order : OnceAround Q.classOf (endpointSuccessor E)
  gauge : Fin Q.c → LinearGroup
  wordProduct : ∀ q,
    transportPrefix H.returnLinear (order.vertex q) (order.size q)=
      gauge q * H.linear (B.boundaryWord q) * (gauge q)⁻¹
  inverseReturn : ∀ i, H.returnLinear (E.mate i)=(H.returnLinear i)⁻¹

theorem actual_cycle_identity (A : EndpointCircuitSupply H)
    (h : IdentityHolonomy H) (q : Fin Q.c) :
    transportPrefix H.returnLinear (A.order.vertex q) (A.order.size q)=1 := by
  rw [A.wordProduct,h q,mul_one,mul_inv_cancel]

/-- Construct compatible frames from the actual cyclic products. -/
def framesOfCircuit (P : PreservingData H) (A : EndpointCircuitSupply H)
    (h : IdentityHolonomy H) : VectorFrames Q where
  frame := cycleFrame A.order H.returnLinear
  pairLinear := fun e => H.returnLinear (firstOccurrence E e)
  frameStart := by
    intro e
    have he := cycleFrame_step A.order H.returnLinear
      (actual_cycle_identity H A h) (firstOccurrence E e)
    simpa only [endpointSuccessor,mate_firstOccurrence,firstOccurrence,secondOccurrence] using he
  frameEnd := by
    intro e
    have he := cycleFrame_step A.order H.returnLinear
      (actual_cycle_identity H A h) (secondOccurrence E e)
    rw [endpointSuccessor,mate_secondOccurrence] at he
    have hinv := A.inverseReturn (firstOccurrence E e)
    rw [mate_firstOccurrence] at hinv
    rw [hinv] at he
    change cycleFrame A.order H.returnLinear (secondOccurrence E e)=
      H.returnLinear (firstOccurrence E e) *
        cycleFrame A.order H.returnLinear (E.next (firstOccurrence E e))
    rw [he,← mul_assoc,mul_inv_cancel,one_mul]
  preservedStart := by
    intro e
    have he := class_partner Q (firstOccurrence E e) false
    simpa [ExteriorData.partnerVertex,P.reversed,mate_firstOccurrence,
      firstOccurrence,secondOccurrence] using he.symm
  preservedEnd := by
    intro e
    have he := class_partner Q (firstOccurrence E e) true
    simpa [ExteriorData.partnerVertex,P.reversed,mate_firstOccurrence,
      firstOccurrence,secondOccurrence] using he.symm

end ActualFrames
end CurvedDudeney.Epsilon
