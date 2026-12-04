import CurvedDudeney.Epsilon.RoundTwoT3S0
import CurvedDudeney.Epsilon.RoundTwoT3S36
import CurvedDudeney.Epsilon.RoundTwoT3S72
import CurvedDudeney.Epsilon.RoundTwoT3S108

set_option autoImplicit false
namespace CurvedDudeney.Epsilon
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem r2Triangle3_checked : (r2SquareProfiles.flatMap (Delta.modelsFor r2Triangle3)).all fastCheckModel = true := by
  have h : r2SquareProfiles = r2SChunk3_0 ++ r2SChunk3_36 ++ r2SChunk3_72 ++ r2SChunk3_108 := by rfl
  rw [h]
  simp only [List.flatMap_append,List.all_append,r2T3S0_checked,r2T3S36_checked,r2T3S72_checked,r2T3S108_checked,Bool.true_and]

end CurvedDudeney.Epsilon
