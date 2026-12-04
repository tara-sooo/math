import CurvedDudeney.Contracts
import CurvedDudeney.Alpha.Small

namespace CurvedDudeney.Alpha

def Deliverables : Prop :=
  JordanDiskEquivalence ∧ JordanPieceTopology ∧ CutExtraction ∧
  SmallExclusion ∧ SmallScaleRigidity

end CurvedDudeney.Alpha
