import CurvedDudeney.Epsilon.RoundTwoT2S0
import CurvedDudeney.Epsilon.RoundTwoT2S36
import CurvedDudeney.Epsilon.RoundTwoT2S72
import CurvedDudeney.Epsilon.RoundTwoT2S108

set_option autoImplicit false
namespace CurvedDudeney.Epsilon
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem r2Triangle2_checked : (r2SquareProfiles.flatMap (Delta.modelsFor r2Triangle2)).all fastCheckModel = true := by
  have h : r2SquareProfiles = r2SChunk2_0 ++ r2SChunk2_36 ++ r2SChunk2_72 ++ r2SChunk2_108 := by rfl
  rw [h]
  simp only [List.flatMap_append,List.all_append,r2T2S0_checked,r2T2S36_checked,r2T2S72_checked,r2T2S108_checked,Bool.true_and]

end CurvedDudeney.Epsilon
