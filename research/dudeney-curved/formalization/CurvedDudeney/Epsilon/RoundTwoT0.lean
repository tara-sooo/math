import CurvedDudeney.Epsilon.RoundTwoT0S0
import CurvedDudeney.Epsilon.RoundTwoT0S12
import CurvedDudeney.Epsilon.RoundTwoT0S24
import CurvedDudeney.Epsilon.RoundTwoT0S36
import CurvedDudeney.Epsilon.RoundTwoT0S48
import CurvedDudeney.Epsilon.RoundTwoT0S60
import CurvedDudeney.Epsilon.RoundTwoT0S72
import CurvedDudeney.Epsilon.RoundTwoT0S84
import CurvedDudeney.Epsilon.RoundTwoT0S96
import CurvedDudeney.Epsilon.RoundTwoT0S108
import CurvedDudeney.Epsilon.RoundTwoT0S120
import CurvedDudeney.Epsilon.RoundTwoT0S132

set_option autoImplicit false
namespace CurvedDudeney.Epsilon
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem r2Triangle0_checked : (r2SquareProfiles.flatMap (Delta.modelsFor r2Triangle0)).all fastCheckModel = true := by
  have h : r2SquareProfiles = r2SChunk0_0 ++ r2SChunk0_12 ++ r2SChunk0_24 ++ r2SChunk0_36 ++ r2SChunk0_48 ++ r2SChunk0_60 ++ r2SChunk0_72 ++ r2SChunk0_84 ++ r2SChunk0_96 ++ r2SChunk0_108 ++ r2SChunk0_120 ++ r2SChunk0_132 := by rfl
  rw [h]
  simp only [List.flatMap_append,List.all_append,r2T0S0_checked,r2T0S12_checked,r2T0S24_checked,r2T0S36_checked,r2T0S48_checked,r2T0S60_checked,r2T0S72_checked,r2T0S84_checked,r2T0S96_checked,r2T0S108_checked,r2T0S120_checked,r2T0S132_checked,Bool.true_and]

end CurvedDudeney.Epsilon
