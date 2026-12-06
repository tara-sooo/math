import CurvedDudeney.EnumerationFree.Endpoint
import CurvedDudeney.Alpha.Small
import CurvedDudeney.Eta
import CurvedDudeney.Eta.RoundTwoImpl

set_option autoImplicit false
noncomputable section
namespace CurvedDudeney.EnumerationFree
open scoped Classical

/-- One actual instance of the finite stage. All later data are tied to
the same synchronized dissection; no candidate model occurs. -/
structure ActualFiniteInstance where
  D : Three
  I : Incidence D
  J : IncidenceGeometry I
  F : Skeleton I
  skeleton : Beta.SkeletonCertificate F
  finite : FiniteResidual F
  W : WholeArcPartition F
  sync : SynchronizedIncidence W
  exterior : ExteriorData sync
  budget : ExteriorBudget exterior
  corners : CornerComponents exterior
  balance : CornerBalances corners
  classes : EndpointClasses corners
  words : StripWords classes
  holonomy : HolonomyData words

def CertifiedRegimeSplit : Prop :=
  ∀ A : ActualFiniteInstance, RegimeSplit A.holonomy

def CertifiedMixedInfinite : Prop :=
  ∀ (A : ActualFiniteInstance), MixedInfiniteData A.holonomy → False

def CertifiedFirstArea : Prop :=
  ∀ A : ActualFiniteInstance, RationalMotionCoefficients A.holonomy →
    Nonempty (FirstAreaEncoding Zeta.realCyclotomic)

def CertifiedPreservingCount : Prop :=
  ∀ A : ActualFiniteInstance, PreservingData A.holonomy →
    PreservingCount A.classes

def CertifiedMaximalCountExclusion : Prop :=
  ∀ A : ActualFiniteInstance, PreservingData A.holonomy →
    LocalizedPairs A.exterior → A.classes.c=A.exterior.m → False

def CertifiedIdentityArea : Prop :=
  ∀ A : ActualFiniteInstance, PreservingData A.holonomy →
    A.classes.c+2=A.exterior.m → IdentityHolonomy A.holonomy →
    Nonempty (SecondAreaEncoding A.classes)

def CertifiedHalfTurns : Prop :=
  ∀ A : ActualFiniteInstance, PreservingData A.holonomy →
    A.classes.c+2=A.exterior.m → ¬ IdentityHolonomy A.holonomy →
    Nonempty (HalfTurnData A.holonomy)

def CertifiedTerminalData : Prop :=
  ∀ (A : ActualFiniteInstance) (H : HalfTurnData A.holonomy), TerminalData H

def CertifiedSevenRigidity : Prop :=
  ∀ A : ActualFiniteInstance, A.exterior.m=7 → Nonempty (SevenRigidity A.classes)

def FullSquaresCross (A : ActualFiniteInstance) : Prop :=
  ∀ r : Fin 7, 3≤r.val → A.exterior.sideDegree r=1 →
    ∀ i, A.exterior.side i=r → A.exterior.onSource (A.exterior.mate i)

/-- Section 8: three structural cases, not a generated list. -/
structure SixPairCases : Prop where
  small : ∀ (A : ActualFiniteInstance) (H : HalfTurnData A.holonomy),
    TerminalData H → PreservingData A.holonomy → A.exterior.m=6 →
    (∀ r : Fin 7, A.exterior.sideDegree r≤2) → False
  branchSource : ∀ (A : ActualFiniteInstance) (H : HalfTurnData A.holonomy),
    TerminalData H → PreservingData A.holonomy → A.exterior.m=6 →
    ∀ r : Fin 7, r.val<3 → 2<A.exterior.sideDegree r → False
  branchTarget : ∀ (A : ActualFiniteInstance) (H : HalfTurnData A.holonomy),
    TerminalData H → PreservingData A.holonomy → A.exterior.m=6 →
    ∀ r : Fin 7, 3≤r.val → 2<A.exterior.sideDegree r → False

/-- Section 9: full-side cases, with the two-full-side split explicit. -/
structure SevenPairCases : Prop where
  noFull : ∀ (A : ActualFiniteInstance) (H : HalfTurnData A.holonomy),
    TerminalData H → PreservingData A.holonomy → A.exterior.m=7 →
    SevenRigidity A.classes → fullSquareCount A.exterior=0 → False
  oneFull : ∀ (A : ActualFiniteInstance) (H : HalfTurnData A.holonomy),
    TerminalData H → PreservingData A.holonomy → A.exterior.m=7 →
    SevenRigidity A.classes → fullSquareCount A.exterior=1 → False
  twoCross : ∀ (A : ActualFiniteInstance) (H : HalfTurnData A.holonomy),
    TerminalData H → PreservingData A.holonomy → A.exterior.m=7 →
    SevenRigidity A.classes → fullSquareCount A.exterior=2 →
    FullSquaresCross A → False
  twoMate : ∀ (A : ActualFiniteInstance) (H : HalfTurnData A.holonomy),
    TerminalData H → PreservingData A.holonomy → A.exterior.m=7 →
    SevenRigidity A.classes → fullSquareCount A.exterior=2 →
    ¬ FullSquaresCross A → False

/-- Named proof obligations. A record of propositions is not a proof of
those propositions; each field must be supplied by its owning role. -/
structure Providers : Prop where
  cut : CertifiedCutExtraction
  skeleton : CertifiedSkeletonConstruction
  bad : CertifiedTwoBadFromInfinite
  straight : CertifiedStraightTerminal
  partition : CertifiedWholeArcPartition
  sync : CertifiedSynchronization
  exterior : CertifiedExterior
  corners : CertifiedCornerRanks
  strips : CertifiedStripWords
  regime : CertifiedRegimeSplit
  mixed : CertifiedMixedInfinite
  firstArea : CertifiedFirstArea
  preservingCount : CertifiedPreservingCount
  maximalCount : CertifiedMaximalCountExclusion
  identityArea : CertifiedIdentityArea
  halfTurns : CertifiedHalfTurns
  terminalData : CertifiedTerminalData
  sevenRigidity : CertifiedSevenRigidity
  six : SixPairCases
  seven : SevenPairCases

theorem finite_contradiction (P : Providers) (A : ActualFiniteInstance) : False := by
  rcases P.regime A with h | h | h
  · obtain ⟨M⟩ := h
    exact P.mixed A M
  · obtain ⟨L⟩ := P.firstArea A h
    exact first_area_from_system Zeta.realCyclotomic scale_not_realCyclotomic L
  · obtain ⟨R⟩ := h
    have hm := exterior_six_or_seven A.budget
    have hm4 : 4≤A.exterior.m := by omega
    have PC := P.preservingCount A R
    have hmax : A.classes.c≠A.exterior.m := by
      intro h
      obtain ⟨L⟩ := PC.localized h
      exact P.maximalCount A R L h
    have hc := preserving_count_middle R PC hm4 hmax
    have hn : ¬ IdentityHolonomy A.holonomy := by
      intro hi
      obtain ⟨L⟩ := P.identityArea A R hc hi
      exact second_area_from_system hc L
    obtain ⟨H⟩ := P.halfTurns A R hc hn
    have T := P.terminalData A H
    rcases hm with h6 | h7
    · by_cases hs : ∀ r : Fin 7, A.exterior.sideDegree r≤2
      · exact P.six.small A H T R h6 hs
      · push_neg at hs
        obtain ⟨r,hr⟩ := hs
        by_cases ht : r.val<3
        · exact P.six.branchSource A H T R h6 r ht hr
        · exact P.six.branchTarget A H T R h6 r (by omega) hr
    · obtain ⟨V⟩ := P.sevenRigidity A h7
      have hb := V.fullBound
      have cases : fullSquareCount A.exterior=0 ∨
          fullSquareCount A.exterior=1 ∨ fullSquareCount A.exterior=2 := by omega
      rcases cases with h0 | h1 | h2
      · exact P.seven.noFull A H T R h7 V h0
      · exact P.seven.oneFull A H T R h7 V h1
      · by_cases hx : FullSquaresCross A
        · exact P.seven.twoCross A H T R h7 V h2 hx
        · exact P.seven.twoMate A H T R h7 V h2 hx

theorem finiteResidual_enumerationFree (bad : CertifiedTwoBadFromInfinite)
    (terminal : CertifiedStraightTerminal) {D : Three} {I : Incidence D}
    (J : IncidenceGeometry I) {F : Skeleton I} (S : Beta.SkeletonCertificate F) :
    FiniteResidual F := by
  by_contra h
  exact terminal D I J F S (bad D I J F S h)

theorem exclude_three_enumerationFree (P : Providers) : Three → False := by
  intro D
  obtain ⟨I,⟨J⟩⟩ := P.cut D
  obtain ⟨F,S⟩ := P.skeleton D I J
  have hF := finiteResidual_enumerationFree P.bad P.straight J S
  obtain ⟨W⟩ := P.partition D I J F S hF
  obtain ⟨G⟩ := P.sync D I J F S hF W
  obtain ⟨E,B⟩ := P.exterior D I J F W G
  obtain ⟨C,K⟩ := P.corners D I J F W G E B
  obtain ⟨Q,L,⟨H⟩⟩ := P.strips D I F W G E B C K
  exact finite_contradiction P ⟨D,I,J,F,S,hF,W,G,E,B,C,K,Q,L,H⟩

theorem assemble_enumerationFree (P : Providers) : MinimumFour := by
  refine ⟨Eta.upper, ?_⟩
  intro k hk hd
  by_cases hs : k<3
  · exact Alpha.smallExclusion k hs hd
  · have he : k=3 := by omega
    subst k
    obtain ⟨D⟩ := (dissection_iff triangle (square equalAreaSide) 3).mp hd
    exact exclude_three_enumerationFree P D

theorem assemble_arbitrary_enumerationFree (P : Providers) : ArbitraryScaleMinimumFour :=
  assemble_arbitrary (assemble_enumerationFree P) Eta.smallScaleRigidity

theorem assemble_enumerationFree_with_rigidity (P : Providers) :
    MinimumFour ∧ ArbitraryScaleMinimumFour ∧ SquareSideRigidity :=
  ⟨assemble_enumerationFree P,assemble_arbitrary_enumerationFree P,Eta.squareSideRigidity⟩

end CurvedDudeney.EnumerationFree
