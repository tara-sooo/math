import CurvedDudeney.Delta.Transport
import CurvedDudeney.Delta.Alternating
import CurvedDudeney.Delta.GenerationProof
import CurvedDudeney.Delta.GeneratorDiagnostics
import CurvedDudeney.Delta.Trace
import CurvedDudeney.Delta.Visibility

namespace CurvedDudeney.Delta

/-- The original geometric coverage obligation. Not discharged by the
bounded search or by reindexing a witness that has already been constructed. -/
def Coverage (models : List Model) : Prop :=
  ∀ (D : Three) (I : Incidence D) (F : Skeleton I), FiniteResidual F →
    Nonempty (FiniteWitness D models)

end CurvedDudeney.Delta
