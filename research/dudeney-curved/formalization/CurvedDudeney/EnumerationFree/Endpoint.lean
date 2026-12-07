import CurvedDudeney.EnumerationFree.Area
import Mathlib.Data.ZMod.Basic

set_option autoImplicit false
noncomputable section
namespace CurvedDudeney.EnumerationFree
open scoped BigOperators Classical

section EndpointRules
variable {D : Three} {I : Incidence D} {F : Skeleton I}
  {W : WholeArcPartition F} {S : SynchronizedIncidence W} {E : ExteriorData S}
  {C : CornerComponents E} (Q : EndpointClasses C)

theorem class_partner (i : Fin (2*E.m)) (b : Bool) :
    Q.classOf (if b then E.next i else i)=Q.classOf (E.partnerVertex i b) := by
  apply (Q.exactClass _ _).2
  exact Relation.ReflTransGen.single (Or.inl ⟨i,b,rfl,rfl⟩)

def endpointType (i : Fin (2*E.m)) : Finset (Fin Q.c) :=
  {Q.classOf i,Q.classOf (E.next i)}

theorem endpointType_mate (i : Fin (2*E.m)) :
    endpointType Q (E.mate i)=endpointType Q i := by
  have h0 := class_partner Q i false
  have h1 := class_partner Q i true
  cases h : E.reverseEnds i with
  | false =>
    simp [ExteriorData.partnerVertex,h] at h0 h1
    simp [endpointType,h0,h1]
  | true =>
    simp [ExteriorData.partnerVertex,h] at h0 h1
    simp [endpointType,h0,h1,Finset.pair_comm]

/-- Every subset left after removing entire pairs still has an even
number of occurrences of any fixed unordered endpoint-class type. -/
theorem endpoint_type_even (U : Finset (Fin (2*E.m)))
    (hU : ∀ i, i∈U → E.mate i∈U) (a : Finset (Fin Q.c)) :
    ∃ n : ℕ, (U.filter (fun i => endpointType Q i=a)).card=2*n := by
  classical
  let V := U.filter (fun i => endpointType Q i=a)
  let p : V → V := fun i => ⟨E.mate i.val,by
    have hi := Finset.mem_filter.mp i.property
    exact Finset.mem_filter.mpr ⟨hU _ hi.1,(endpointType_mate Q _).trans hi.2⟩⟩
  have hp : Function.Involutive p := fun i =>
    Subtype.ext (E.mate_involutive i.val)
  have hn : ∀ i, p i≠i := fun i he => E.mate_ne i.val (congrArg Subtype.val he)
  obtain ⟨n,hn⟩ := paired_card_even p hp hn
  exact ⟨n,by rw [← Fintype.card_coe V]; exact hn⟩

theorem singleton_adjacent_pair (i : Fin (2*E.m))
    (h : ∀ j, Q.classOf j=Q.classOf i → j=i)
    (hr : E.reverseEnds i=true) :
    E.mate i=E.next.symm i := by
  have hc := class_partner Q i false
  have hv := h _ (hc.symm)
  simp [ExteriorData.partnerVertex,hr] at hv
  exact E.next.injective (hv.trans (E.next.apply_symm_apply i).symm)

def classCount (q : Fin Q.c) (P : Fin (2*E.m) → Prop) : ℕ := by
  classical
  exact (Finset.univ.filter (fun i => Q.classOf i=q ∧ P i)).card
def classT (q : Fin Q.c) : ℕ := classCount Q q (fun i => E.onSource i ∧ E.tip i)
def classS (q : Fin Q.c) : ℕ := classCount Q q (fun i => ¬ E.onSource i ∧ E.tip i)
def classFT (q : Fin Q.c) : ℕ := classCount Q q (fun i => E.onSource i ∧ ¬ E.tip i)
def classFS (q : Fin Q.c) : ℕ := classCount Q q (fun i => ¬ E.onSource i ∧ ¬ E.tip i)
def classSize (q : Fin Q.c) : ℕ := classCount Q q (fun _ => True)

def angleUnits (q : Fin Q.c) : ℤ :=
  2*(classT Q q : ℤ)-3*(classS Q q : ℤ)+6*((classFT Q q : ℤ)-(classFS Q q : ℤ))

end EndpointRules

/-- The modular angle rule gives tip and flat parity without enumerating
any partitions. The half-turn bit is 0 or 1. -/
theorem angle_parity (t s f g h : ℤ)
    (_hh : h=0 ∨ h=1)
    (he : (2*t-3*s+6*(f-g))%12=6*h) :
    t%3=0 ∧ s%2=0 ∧ (f+g)%2=(s/2-t/3+h)%2 := by omega

section Regimes
variable {D : Three} {I : Incidence D} {F : Skeleton I}
  {W : WholeArcPartition F} {S : SynchronizedIncidence W} {E : ExteriorData S}
  {C : CornerComponents E} {Q : EndpointClasses C} {B : StripWords Q}
  (H : HolonomyData B)

def IdentityHolonomy : Prop := ∀ q, H.linear (B.boundaryWord q)=1

def RationalMotionCoefficients : Prop :=
  ∀ i j k, Gamma.motionCoef ((D.motion i).trans H.alignment) j k ∈ Zeta.realCyclotomic

/-- The actual mixed infinite-order regime of section 6.1. The
dihedral character, fixed reflection and identity endpoint rotations
are supply theorems, not conclusions assumed in all regimes. -/
structure MixedInfiniteData where
  rotation : Word
  reflection : Word
  rotationDet : (H.determinant rotation).val=1
  reflectionDet : (H.determinant reflection).val=-1
  infiniteOrder : ∀ n : ℕ, 0<n → (H.linear rotation)^n≠1
  reflectionSquare : (H.linear reflection)^2=1
  dihedral : H.linear reflection*H.linear rotation*(H.linear reflection)⁻¹ =
    (H.linear rotation)⁻¹
  returnOnly : ∀ i, H.returnLinear i=1 ∨ H.returnLinear i=H.linear reflection
  identity : IdentityHolonomy H
  parityCharacter : Word →* Multiplicative (ZMod 2)
  nontrivial : ∃ w, parityCharacter w≠1
  killsN : ∀ j, parityCharacter (B.Nloop j)=1

/-- All remaining exterior returns preserve orientation. N has finite
twelfth-root image, but the full linear group is not contained in it. -/
structure PreservingData where
  returnDet : ∀ i, (H.returnLinear i).val.det=1
  reversed : ∀ i, E.reverseEnds i=true
  rotations12 : Subgroup LinearGroup
  rotationCard : ∀ a ∈ rotations12, a^12=1
  returnIn : ∀ i, H.returnLinear i∈rotations12
  NImage : ∀ j, H.linear (B.Nloop j)∈rotations12
  notAll : ∃ w, H.linear w∉rotations12
  orientedAbelian : (∑ q : Fin Q.c, wordAb (B.boundaryWord q))=0

def RegimeSplit : Prop :=
  Nonempty (MixedInfiniteData H) ∨ RationalMotionCoefficients H ∨ Nonempty (PreservingData H)

theorem preserving_not_disks_only (P : PreservingData H) (hc : Q.c+4=E.m) : False := by
  have hR := strip_relation B.blocks
  have hA : B.blocks.annuli=0 := by omega
  have hB : B.blocks.mobius=0 := by omega
  have ha : Set.range B.bridge = ∅ := by
    ext w
    constructor
    · rintro ⟨i,_⟩
      have hi := i.isLt
      omega
    · intro h
      exact h.elim
  have hb : Set.range B.core = ∅ := by
    ext w
    constructor
    · rintro ⟨i,_⟩
      have hi := i.isLt
      omega
    · intro h
      exact h.elim
  have hg := B.generation
  simp only [ha,hb,Set.union_empty] at hg
  have hs : Subgroup.closure (Set.range B.Nloop) ≤ P.rotations12.comap H.linear := by
    apply (Subgroup.closure_le _).mpr
    rintro w ⟨j,rfl⟩
    exact P.NImage j
  rw [hg] at hs
  obtain ⟨w,hw⟩ := P.notAll
  exact hw (hs (show w∈(⊤ : Subgroup Word) from trivial))

end Regimes

/-- The c=m localization is a pure permutation obligation. No planarity
or genus theorem is used. A cyclic arc is delimited by the first arrival
at its end, preserving the actual side order. -/
def cyclicArc {X : Type} (next : Equiv.Perm X) (u v x : X) : Prop :=
  ∃ n : ℕ, Delta.iterateMap next n u=x ∧
    ∀ j≤n, Delta.iterateMap next j u≠v

structure LocalizedPairs {D : Three} {I : Incidence D} {F : Skeleton I}
    {W : WholeArcPartition F} {S : SynchronizedIncidence W} (E : ExteriorData S) where
  mixing : Fin 7
  sourceMix : mixing.val<3
  Tinternal : ∀ i, E.onSource i → E.onSource (E.mate i) → E.side i=E.side (E.mate i)
  Tcross : ∀ i, E.onSource i → ¬ E.onSource (E.mate i) → E.side i=mixing
  Sbarrier : ∀ i, ¬ E.onSource i → ¬ E.onSource (E.mate i) →
    (∀ j, ¬ E.onSource j → E.onSource (E.mate j) → cyclicArc E.next i (E.mate i) j) ∨
    (∀ j, ¬ E.onSource j → E.onSource (E.mate j) → cyclicArc E.next (E.mate i) i j)

structure PreservingCount {D : Three} {I : Incidence D} {F : Skeleton I}
    {W : WholeArcPartition F} {S : SynchronizedIncidence W} {E : ExteriorData S}
    {C : CornerComponents E} (Q : EndpointClasses C) : Prop where
  upper : Q.c≤E.m
  parity : Q.c%2=E.m%2
  localized : Q.c=E.m → Nonempty (LocalizedPairs E)

theorem preserving_count_middle {D : Three} {I : Incidence D} {F : Skeleton I}
    {W : WholeArcPartition F} {S : SynchronizedIncidence W} {E : ExteriorData S}
    {C : CornerComponents E} {Q : EndpointClasses C} {B : StripWords Q}
    {H : HolonomyData B} (P : PreservingData H) (PC : PreservingCount Q)
    (hm : 4≤E.m) (hmax : Q.c≠E.m) : Q.c+2=E.m := by
  rcases strip_count_preserving E.m Q.c B.blocks.annuli B.blocks.mobius hm
    (strip_relation B.blocks) PC.upper PC.parity with h|h|h
  · exact (preserving_not_disks_only H P h).elim
  · exact h
  · exact (hmax h).elim

/-- The half-turn result has exactly two exceptional endpoint classes,
one rank-one annular corner component, not an absence of invisible
unicyclic components. -/
structure HalfTurnData {D : Three} {I : Incidence D} {F : Skeleton I}
    {W : WholeArcPartition F} {S : SynchronizedIncidence W} {E : ExteriorData S}
    {C : CornerComponents E} {Q : EndpointClasses C} {B : StripWords Q}
    (H : HolonomyData B) where
  cExact : Q.c+2=E.m
  H1 : Fin Q.c
  H2 : Fin Q.c
  distinct : H1≠H2
  sameCorner : Q.classCorner H1=Q.classCorner H2
  rankOne : C.rank (Q.classCorner H1)=1
  exceptional : ∀ q, H.linear (B.boundaryWord q)≠1 ↔ q=H1 ∨ q=H2
  halfTurn : ∀ q, q=H1 ∨ q=H2 → (H.linear (B.boundaryWord q)).val =
    -(1 : Matrix (Fin 2) (Fin 2) ℝ)
  residue : ∀ q, angleUnits Q q % 12 =
    if q=H1 ∨ q=H2 then 6 else 0
  singleClassTrees : ∀ q, q≠H1 → q≠H2 → C.rank (Q.classCorner q)=0

theorem halfTurn_tip_parity {D : Three} {I : Incidence D} {F : Skeleton I}
    {W : WholeArcPartition F} {S : SynchronizedIncidence W} {E : ExteriorData S}
    {C : CornerComponents E} {Q : EndpointClasses C} {B : StripWords Q}
    {H : HolonomyData B} (A : HalfTurnData H) (q : Fin Q.c) :
    (classT Q q : ℤ)%3=0 ∧ (classS Q q : ℤ)%2=0 := by
  have h := A.residue q
  unfold angleUnits at h
  split at h <;> omega

def fullSquareCount {D : Three} {I : Incidence D} {F : Skeleton I}
    {W : WholeArcPartition F} {S : SynchronizedIncidence W} (E : ExteriorData S) : ℕ :=
  (Finset.univ.filter (fun r : Fin 7 => 3≤r.val ∧ E.sideDegree r=1)).card

/-- Concrete terminal input for sections 8–9. All actual class,
component, angle, mate and side-length data are retained. -/
structure TerminalData {D : Three} {I : Incidence D} {F : Skeleton I}
    {W : WholeArcPartition F} {S : SynchronizedIncidence W} {E : ExteriorData S}
    {C : CornerComponents E} {Q : EndpointClasses C} {B : StripWords Q}
    {H : HolonomyData B} (A : HalfTurnData H) : Prop where
  singleton : classSize Q A.H1=1 ∨ classSize Q A.H2=1
  YHnotAllTips : C.s C.Y+C.s (Q.classCorner A.H1)<4
  sourceOriginalSingleton : ∀ i j, i≠j → E.onSource i → E.onSource j →
    i∉E.added → j∉E.added → ¬ E.tip i → ¬ E.tip j →
    classSize Q (Q.classOf i)=1 → classSize Q (Q.classOf j)=1 → False
  targetOriginalSingleton : ∀ i j, i≠j → ¬ E.onSource i → ¬ E.onSource j →
    i∉E.added → j∉E.added → ¬ E.tip i → ¬ E.tip j →
    classSize Q (Q.classOf i)=1 → classSize Q (Q.classOf j)=1 → False

structure SevenRigidity {D : Three} {I : Incidence D} {F : Skeleton I}
    {W : WholeArcPartition F} {S : SynchronizedIncidence W} {E : ExteriorData S}
    {C : CornerComponents E} (Q : EndpointClasses C) where
  unsplit : E.splitS=0
  addedCount : E.added.card+1=8-(E.jT+E.jS)
  U : Fin C.count
  V : Fin C.count
  distinct : U≠V ∧ U≠C.Y ∧ V≠C.Y
  trees : C.rank U=0 ∧ C.rank V=0
  squareTips : C.s U=2 ∧ C.s V=2
  otherTips : ∀ q, q≠U → q≠V → C.s q=0
  fullBound : fullSquareCount E≤2

end CurvedDudeney.EnumerationFree
