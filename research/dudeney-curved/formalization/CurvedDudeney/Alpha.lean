import CurvedDudeney.Contracts

namespace CurvedDudeney.Alpha

def Deliverables : Prop :=
  JordanDiskEquivalence ∧ JordanPieceTopology ∧ CutExtraction ∧
  SmallExclusion ∧ SmallScaleRigidity

end CurvedDudeney.Alpha
