import CurvedDudeney.Epsilon.RoundTwoT4S0
import CurvedDudeney.Epsilon.RoundTwoT4S36
import CurvedDudeney.Epsilon.RoundTwoT4S72
import CurvedDudeney.Epsilon.RoundTwoT4S108

set_option autoImplicit false
namespace CurvedDudeney.Epsilon
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem r2Triangle4_checked : (r2SquareProfiles.flatMap (Delta.modelsFor r2Triangle4)).all fastCheckModel = true := by
  have h : r2SquareProfiles = r2SChunk4_0 ++ r2SChunk4_36 ++ r2SChunk4_72 ++ r2SChunk4_108 := by rfl
  rw [h]
  simp only [List.flatMap_append,List.all_append,r2T4S0_checked,r2T4S36_checked,r2T4S72_checked,r2T4S108_checked,Bool.true_and]

end CurvedDudeney.Epsilon
