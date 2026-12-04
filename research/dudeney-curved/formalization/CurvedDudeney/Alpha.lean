import CurvedDudeney.Contracts
import CurvedDudeney.Alpha.Small
import CurvedDudeney.Alpha.Topology
import CurvedDudeney.Alpha.Transport

namespace CurvedDudeney.Alpha

def Deliverables : Prop :=
  JordanDiskEquivalence ∧ JordanPieceTopology ∧ CutExtraction ∧
  SmallExclusion ∧ SmallScaleRigidity

/-- Remaining Alpha obligations are explicit arguments, not hidden assumptions. -/
theorem deliverables_of_remaining (disk : JordanDiskEquivalence)
    (cuts : CutExtraction) (scale : SmallScaleRigidity) : Deliverables :=
  ⟨disk, jordanPieceTopology, cuts, smallExclusion, scale⟩

end CurvedDudeney.Alpha
