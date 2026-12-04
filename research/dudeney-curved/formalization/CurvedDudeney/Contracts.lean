import CurvedDudeney.Finite

set_option autoImplicit false
noncomputable section
namespace CurvedDudeney

/-- The checked integration combinator has only explicit proof parameters.
The individual providers are not claimed to exist yet. -/
def FiniteCase : Prop :=
  ∀ (D : Three) (I : Incidence D) (F : Skeleton I), FiniteResidual F → False

def InfiniteCase : Prop :=
  ∀ (D : Three) (I : Incidence D) (F : Skeleton I), ¬ FiniteResidual F → False

theorem exclude_three (a : CutExtraction) (b : BuildSkeleton)
    (d : FiniteCase) (g : InfiniteCase) : Three → False := by
  intro D
  obtain ⟨I⟩ := a D
  obtain ⟨F⟩ := b D I
  by_cases h : FiniteResidual F
  · exact d D I F h
  · exact g D I F h

theorem assemble (small : SmallExclusion) (a : CutExtraction) (b : BuildSkeleton)
    (d : FiniteCase) (g : InfiniteCase) (upper : UpperBound) : MinimumFour := by
  refine ⟨upper, ?_⟩
  intro k hk hd
  by_cases hs : k < 3
  · exact small k hs hd
  · have he : k = 3 := by omega
    subst k
    obtain ⟨D⟩ := (dissection_iff triangle (square equalAreaSide) 3).mp hd
    exact exclude_three a b d g D

theorem assemble_arbitrary (fixed : MinimumFour) (rigid : SmallScaleRigidity) :
    ArbitraryScaleMinimumFour := by
  refine ⟨fixed.1, ?_⟩
  intro s hs k hk hd
  have he := rigid s k hs hk hd
  subst s
  exact fixed.2 k hk hd

end CurvedDudeney
