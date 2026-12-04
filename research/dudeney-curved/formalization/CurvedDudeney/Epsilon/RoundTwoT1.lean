import CurvedDudeney.Epsilon.RoundTwoT1S0
import CurvedDudeney.Epsilon.RoundTwoT1S36
import CurvedDudeney.Epsilon.RoundTwoT1S72
import CurvedDudeney.Epsilon.RoundTwoT1S108

set_option autoImplicit false
namespace CurvedDudeney.Epsilon
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem r2Triangle1_checked : (r2SquareProfiles.flatMap (Delta.modelsFor r2Triangle1)).all fastCheckModel = true := by
  have h : r2SquareProfiles = r2SChunk1_0 ++ r2SChunk1_36 ++ r2SChunk1_72 ++ r2SChunk1_108 := by rfl
  rw [h]
  simp only [List.flatMap_append,List.all_append,r2T1S0_checked,r2T1S36_checked,r2T1S72_checked,r2T1S108_checked,Bool.true_and]

end CurvedDudeney.Epsilon
