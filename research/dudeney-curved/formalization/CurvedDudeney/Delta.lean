import CurvedDudeney.Contracts

namespace CurvedDudeney.Delta

/-- The actual pairing must be shared by coverage, metric and algebra.
The final provider additionally supplies the retained-cycle/phase bridge. -/
def Coverage (models : List Model)
    (admissible : (M : Model) → Cover M → Pairing M → Prop) : Prop :=
  ∀ (D : Three) (I : Incidence D) (F : Skeleton I), FiniteResidual F →
    ∃ M ∈ models, ∃ (C : Cover M) (P : Pairing M),
      admissible M C P ∧ PositiveMetric P

end CurvedDudeney.Delta
