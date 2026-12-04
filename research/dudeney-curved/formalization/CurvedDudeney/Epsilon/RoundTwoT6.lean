import CurvedDudeney.Epsilon.RoundTwoT6S0
import CurvedDudeney.Epsilon.RoundTwoT6S36
import CurvedDudeney.Epsilon.RoundTwoT6S72
import CurvedDudeney.Epsilon.RoundTwoT6S108

set_option autoImplicit false
namespace CurvedDudeney.Epsilon
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem r2Triangle6_checked : (r2SquareProfiles.flatMap (Delta.modelsFor r2Triangle6)).all fastCheckModel = true := by
  have h : r2SquareProfiles = r2SChunk6_0 ++ r2SChunk6_36 ++ r2SChunk6_72 ++ r2SChunk6_108 := by rfl
  rw [h]
  simp only [List.flatMap_append,List.all_append,r2T6S0_checked,r2T6S36_checked,r2T6S72_checked,r2T6S108_checked,Bool.true_and]

end CurvedDudeney.Epsilon
