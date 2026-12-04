import CurvedDudeney.Contracts

namespace CurvedDudeney.Beta

def RankReduction : Prop :=
  ∀ (D : Three) (I : Incidence D) (F : Skeleton I),
    SimpleRay F → ∃ G : MaterialGraph D, G.RankTwo

def Deliverables : Prop := BuildSkeleton ∧ InfiniteRay ∧ RankReduction

end CurvedDudeney.Beta
