import CurvedDudeney.Contracts

namespace CurvedDudeney.Beta

def RankReduction : Prop :=
  ∀ (D : Three) (I : Incidence D) (F : Skeleton I) (R : SimpleRay F),
    Nonempty (RecurrentCore R)

def Deliverables : Prop := BuildSkeleton ∧ InfiniteRay ∧ RankReduction

end CurvedDudeney.Beta
