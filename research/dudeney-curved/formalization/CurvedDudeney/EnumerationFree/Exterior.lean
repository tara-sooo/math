import CurvedDudeney.EnumerationFree.Synchronization
import CurvedDudeney.EnumerationFree.LinearAlgebra
import CurvedDudeney.Gamma.RoundTwoImpl

set_option autoImplicit false
noncomputable section
namespace CurvedDudeney.EnumerationFree
open Set
open scoped BigOperators

def sidePlacement (r : Fin 7) : Placement := if r.val<3 then .source else .target
def sideDemand (r : Fin 7) : ℝ := if r.val<3 then 2 else equalAreaSide

/-- Source global order is positive, target global order negative. -/
def globalStartBit {D : Three} {I : Incidence D} {F : Skeleton I}
    {W : WholeArcPartition F} (S : SynchronizedIncidence W)
    (e : Occurrence S.diagram) : Bool :=
  if e.1 = .source then !S.forward e.1 (S.diagram.owner e.2)
  else S.forward e.1 (S.diagram.owner e.2)

/-- The actual isometry along a finite alternating path. Ordinary
overlap steps are the identity on physical coordinates. -/
def pathMotion {D : Three} {G : RetainedDiagram D} {O : Overlap G}
    (P : EdgePath O) : ℕ → (Plane ≃ᵢ Plane)
  | 0 => IsometryEquiv.refl Plane
  | n+1 =>
    if n%2=0 then
      (pathMotion P n).trans (if (P.edge n).1 = .source
        then D.motion (G.owner (P.edge n).2)
        else (D.motion (G.owner (P.edge n).2)).symm)
    else pathMotion P n

/-- Exterior indexing is a bijection with the ACTUAL leaf subtype,
not a list of candidates. The side order has all intervals in physical
boundary order and both copies of every endpoint flag. -/
structure ExteriorData {D : Three} {I : Incidence D} {F : Skeleton I}
    {W : WholeArcPartition F} (S : SynchronizedIncidence W) where
  m : ℕ
  leaf : Fin (2*m) ≃ SyncLeaf S
  next : Equiv.Perm (Fin (2*m))
  side : Fin (2*m) → Fin 7
  sideOrder : Fin 7 → List (Fin (2*m))
  sideNonempty : ∀ r, sideOrder r ≠ []
  sideExact : ∀ r i, i ∈ sideOrder r ↔ side i=r
  sidePerm : ((List.finRange 7).flatMap sideOrder).Perm (List.finRange (2*m))
  sideSuccessor : ∀ r i j, (i,j) ∈ (sideOrder r).zip (sideOrder r).tail → next i=j
  placementExact : ∀ i, (leaf i).val.1=sidePlacement (side i)
  nextPlacement : ∀ i, (leaf (next i)).val.1=(leaf i).val.1
  twoCycles : ∀ i j, (leaf i).val.1=(leaf j).val.1 →
    Relation.ReflTransGen (fun a b => next a=b) i j
  vertex : Fin (2*m) → Plane
  vertexStart : ∀ i, vertex i=S.diagram.placedVertex (leaf i).val.1
    (leaf i).val.2 (globalStartBit S (leaf i).val)
  vertexEnd : ∀ i, vertex (next i)=S.diagram.placedVertex (leaf i).val.1
    (leaf i).val.2 (!globalStartBit S (leaf i).val)
  vertexInjective : ∀ i j, (leaf i).val.1=(leaf j).val.1 → vertex i=vertex j → i=j
  actualSide : ∀ i, Beta.arcPhysical (leaf i).val.1 (S.arc (leaf i).val.2) ⊆
    {x | OnExteriorRow (leaf i).val.1 (side i).val x}
  tipAtSideStart : ∀ r i, (sideOrder r).head?=some i ↔
    side i=r ∧ OuterCorner (leaf i).val.1 (vertex i)
  length : Fin (2*m) → ℝ
  lengthExact : ∀ i, length i=dist (vertex i) (vertex (next i))
  positive : ∀ i, 0<length i
  sideSum : ∀ r, (∑ i : Fin (2*m), if side i=r then length i else 0)=sideDemand r
  mate : Fin (2*m) → Fin (2*m)
  mateExact : ∀ i, leaf (mate i)=syncPartner S (leaf i)
  mateLength : ∀ i, length (mate i)=length i
  reverseEnds : Fin (2*m) → Bool
  bitExact : ∀ i b,
    (syncPath S (leaf i)).bit (syncPath S (leaf i)).length
      (if b then !globalStartBit S (leaf i).val else globalStartBit S (leaf i).val) =
      (if (b != reverseEnds i) then !globalStartBit S (leaf (mate i)).val
        else globalStartBit S (leaf (mate i)).val)
  transportEndpoints : ∀ i b,
    pathMotion (syncPath S (leaf i)) (syncPath S (leaf i)).length
      (vertex (if b then next i else i)) =
      vertex (if b != reverseEnds i then next (mate i) else mate i)
  pairReverse : ∀ i, reverseEnds (mate i)=reverseEnds i
  pairCount : Fin (2*m) ≃ Fin m × Bool
  pairCountExact : ∀ i, pairCount (mate i)=((pairCount i).1,!(pairCount i).2)
  cross : ∃ i, sidePlacement (side i)≠sidePlacement (side (mate i))
  added : Finset (Fin (2*m))
  addedExact : ∀ i, i∈added ↔ ¬ ActualMark D (leaf i).val.1 (vertex i)
  addedCutExact : ∀ i, i∈added ↔ ∃ x ∈ S.cutData.exteriorCuts,
    x.placement=(leaf i).val.1 ∧ x.placed=vertex i

namespace ExteriorData
variable {D : Three} {I : Incidence D} {F : Skeleton I}
  {W : WholeArcPartition F} {S : SynchronizedIncidence W} (E : ExteriorData S)

theorem mate_involutive : Function.Involutive E.mate := by
  intro i
  apply E.leaf.injective
  rw [E.mateExact,E.mateExact,syncPartner_involutive]

theorem mate_ne (i : Fin (2*E.m)) : E.mate i≠i := by
  intro h
  exact syncPartner_ne S (E.leaf i) ((E.mateExact i).symm.trans (congrArg E.leaf h))

def onSource (i : Fin (2*E.m)) : Prop := (E.leaf i).val.1=.source

def tip (i : Fin (2*E.m)) : Prop := OuterCorner (E.leaf i).val.1 (E.vertex i)

def junction (i : Fin (2*E.m)) : Prop :=
  ExteriorJunction D (E.leaf i).val.1 (E.vertex i)

def sideDegree (r : Fin 7) : ℕ := (E.sideOrder r).length

def siteOf (i : Fin (2*E.m)) : DiagramSite S.diagram :=
  ⟨(E.leaf i).val.1,S.diagram.site (E.leaf i).val.1 (E.leaf i).val.2
    (globalStartBit S (E.leaf i).val)⟩

def partnerVertex (i : Fin (2*E.m)) (b : Bool) : Fin (2*E.m) :=
  if b != E.reverseEnds i then E.next (E.mate i) else E.mate i

def endpointLink (i j : Fin (2*E.m)) : Prop :=
  (∃ b : Bool, i=(if b then E.next j else j) ∧ i=E.partnerVertex (E.mate j) (b != E.reverseEnds j)) ∨
  (∃ k b, i=(if b then E.next k else k) ∧ j=E.partnerVertex k b) ∨
  (∃ k b, j=(if b then E.next k else k) ∧ i=E.partnerVertex k b)

-- Only actual pair-induced flag links generate the endpoint classes.
def endpointRelation (i j : Fin (2*E.m)) : Prop :=
  (∃ k (b : Bool), i=(if b then E.next k else k) ∧ j=E.partnerVertex k b) ∨
  (∃ k (b : Bool), j=(if b then E.next k else k) ∧ i=E.partnerVertex k b)

def LT : ℕ := by classical exact (Finset.univ.filter E.onSource).card
def LS : ℕ := by classical exact (Finset.univ.filter (fun i => ¬ E.onSource i)).card
def jT : ℕ := by classical exact (Finset.univ.filter (fun i => E.onSource i ∧ E.junction i)).card
def jS : ℕ := by classical exact (Finset.univ.filter (fun i => ¬ E.onSource i ∧ E.junction i)).card
def splitS : ℕ := by classical exact (Finset.univ.filter
  (fun i => ¬ E.onSource i ∧ E.tip i ∧ E.junction i)).card

end ExteriorData

/-- The exact count equations and cut connectivity of sections 3–4,
proved from synchronized geometry, not numerical profiles. -/
structure ExteriorBudget {D : Three} {I : Incidence D} {F : Skeleton I}
    {W : WholeArcPartition F} {S : SynchronizedIncidence W}
    (E : ExteriorData S) : Prop where
  sourceMin : 6≤E.LT
  sourceMax : E.LT≤8
  targetMin : 5≤E.LS
  sourceSideMin : ∀ r, r.val<3 → 2≤E.sideDegree r
  count : 2*E.m=E.LT+E.LS
  junctions : E.jT+E.jS≤8
  branchBudget : 8-(E.jT+E.jS)≤3
  cutBudget : E.added.card≤8-(E.jT+E.jS)
  countEquation : E.LT+E.LS+(8-(E.jT+E.jS))+E.splitS=15+E.added.card
  sourceBranches : 4-E.jT≤1
  tightPass : S.cutData.passes.card=2 → E.jT=3 ∧ E.jS=2 ∧ E.splitS=0

theorem exterior_six_or_seven {D : Three} {I : Incidence D} {F : Skeleton I}
    {W : WholeArcPartition F} {S : SynchronizedIncidence W}
    {E : ExteriorData S} (B : ExteriorBudget E) : E.m=6 ∨ E.m=7 :=
  six_or_seven _ _ _ _ _ _ B.sourceMin B.targetMin B.count B.countEquation B.cutBudget

def CertifiedExterior : Prop :=
  ∀ (D : Three) (I : Incidence D), IncidenceGeometry I →
    ∀ (F : Skeleton I) (W : WholeArcPartition F) (S : SynchronizedIncidence W),
      ∃ E : ExteriorData S, ExteriorBudget E

/-- Actual connected corner components, including invisible components.
The rank is counted by intrinsic corner edge IDs, not endpoint classes. -/
structure CornerComponents {D : Three} {I : Incidence D} {F : Skeleton I}
    {W : WholeArcPartition F} {S : SynchronizedIncidence W}
    (E : ExteriorData S) where
  count : ℕ
  component : DiagramSite S.diagram → Fin count
  onto : Function.Surjective component
  exactComponent : ∀ x y, component x=component y ↔
    Relation.ReflTransGen (cornerLink S.diagram) x y
  rank : Fin count → ℕ
  rankExact : ∀ x, rank (component x)=arcComponentRank S.diagram x
  rankLeOne : ∀ C, rank C≤1
  Y : Fin count
  sourceTips : ∀ i, E.onSource i → E.tip i → component (E.siteOf i)=Y
  Ytree : rank Y=0
  treeCount : (Finset.univ.filter (fun C => rank C=0)).card + 4=E.m
  addedBranch : ∀ i ∈ E.added, ∃ c (s : Fin (S.diagram.siteCount c)),
    component ⟨c,s⟩=component (E.siteOf i) ∧ 3≤arcDegree S.diagram c s
  degreeRange : ∀ c s, 1≤arcDegree S.diagram c s ∧ arcDegree S.diagram c s≤3

namespace CornerComponents
variable {D : Three} {I : Incidence D} {F : Skeleton I}
  {W : WholeArcPartition F} {S : SynchronizedIncidence W} {E : ExteriorData S}
  (C : CornerComponents E)

def extCount (q : Fin C.count) (P : Fin (2*E.m) → Prop) : ℕ := by
  classical
  exact (Finset.univ.filter (fun i => C.component (E.siteOf i)=q ∧ P i)).card

def t (q : Fin C.count) : ℕ := C.extCount q (fun i => E.onSource i ∧ E.tip i)
def s (q : Fin C.count) : ℕ := C.extCount q (fun i => ¬ E.onSource i ∧ E.tip i)
def FT (q : Fin C.count) : ℕ := C.extCount q (fun i => E.onSource i ∧ ¬ E.tip i)
def FS (q : Fin C.count) : ℕ := C.extCount q (fun i => ¬ E.onSource i ∧ ¬ E.tip i)
def KT (q : Fin C.count) : ℕ := C.extCount q (fun i => E.onSource i ∧ i∈E.added)
def KS (q : Fin C.count) : ℕ := C.extCount q (fun i => ¬ E.onSource i ∧ i∈E.added)
def sigma (q : Fin C.count) : ℕ := C.extCount q (fun i => ¬ E.onSource i ∧ E.tip i ∧ E.junction i)

def branches (q : Fin C.count) (c : Placement) : ℕ := by
  classical
  exact (Finset.univ.filter (fun s : Fin (S.diagram.siteCount c) =>
    C.component ⟨c,s⟩=q ∧ arcDegree S.diagram c s=3)).card

end CornerComponents

/-- Two scalar balances obtained from actual local sectors and the
edge/vertex count. Their elimination is a proved general theorem. -/
structure CornerBalances {D : Three} {I : Incidence D} {F : Skeleton I}
    {W : WholeArcPartition F} {S : SynchronizedIncidence W} {E : ExteriorData S}
    (C : CornerComponents E) : Prop where
  leaf : ∀ q, (C.branches q .source : ℝ)+(C.branches q .target : ℝ)=
    (C.t q : ℝ)+(C.s q : ℝ)-(C.sigma q : ℝ)+(C.KT q : ℝ)+(C.KS q : ℝ)-2+2*(C.rank q : ℝ)
  charge : ∀ q, 2*(C.t q : ℝ)/3+(C.FT q : ℝ)-(C.KT q : ℝ)+(C.branches q .source : ℝ)=
    (C.s q : ℝ)/2+(C.FS q : ℝ)-(C.KS q : ℝ)+(C.sigma q : ℝ)+(C.branches q .target : ℝ)

theorem corner_universal_charge {D : Three} {I : Incidence D} {F : Skeleton I}
    {W : WholeArcPartition F} {S : SynchronizedIncidence W} {E : ExteriorData S}
    {C : CornerComponents E} (B : CornerBalances C) (q : Fin C.count) :
    (C.FT q : ℝ)-(C.FS q : ℝ)+2*((C.branches q .source : ℝ)-(C.KT q : ℝ)) =
      (C.t q : ℝ)/3+3*(C.s q : ℝ)/2-2+2*(C.rank q : ℝ) :=
  dudeney_angle_charge _ _ _ _ _ _ _ _ _ _ (B.leaf q) (B.charge q)

def CertifiedCornerRanks : Prop :=
  ∀ (D : Three) (I : Incidence D), IncidenceGeometry I →
    ∀ (F : Skeleton I) (W : WholeArcPartition F) (S : SynchronizedIncidence W)
      (E : ExteriorData S), ExteriorBudget E →
        ∃ C : CornerComponents E, CornerBalances C

end CurvedDudeney.EnumerationFree
