import CurvedDudeney.Contracts

namespace CurvedDudeney.Delta

def Coverage (models : List Model) : Prop :=
  ∀ (D : Three) (I : Incidence D) (F : Skeleton I), FiniteResidual F →
    Nonempty (FiniteWitness D models)

end CurvedDudeney.Delta
