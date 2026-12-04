import CurvedDudeney.Epsilon.RoundTwoT5S0
import CurvedDudeney.Epsilon.RoundTwoT5S36
import CurvedDudeney.Epsilon.RoundTwoT5S72
import CurvedDudeney.Epsilon.RoundTwoT5S108

set_option autoImplicit false
namespace CurvedDudeney.Epsilon
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem r2Triangle5_checked : (r2SquareProfiles.flatMap (Delta.modelsFor r2Triangle5)).all fastCheckModel = true := by
  have h : r2SquareProfiles = r2SChunk5_0 ++ r2SChunk5_36 ++ r2SChunk5_72 ++ r2SChunk5_108 := by rfl
  rw [h]
  simp only [List.flatMap_append,List.all_append,r2T5S0_checked,r2T5S36_checked,r2T5S72_checked,r2T5S108_checked,Bool.true_and]

end CurvedDudeney.Epsilon
