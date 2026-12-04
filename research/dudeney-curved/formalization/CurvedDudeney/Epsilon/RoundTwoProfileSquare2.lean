import CurvedDudeney.Epsilon.RoundTwoProfileLiterals
import CurvedDudeney.Epsilon.FastOwnerUniverse

set_option autoImplicit false
namespace CurvedDudeney.Epsilon

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
set_option profiler true in
theorem r2SquareChunk2_eq : profilesStarting false r2SquareStart2 = [r2Square90,r2Square91,r2Square92,r2Square93,r2Square94,r2Square95,r2Square96,r2Square97,r2Square98,r2Square99,r2Square100,r2Square101] := by
  rw [← profilesStartingFast_eq]
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
set_option profiler true in
theorem r2SquareChunk3_eq : profilesStarting false r2SquareStart3 = [r2Square102,r2Square103,r2Square104,r2Square105,r2Square106,r2Square107,r2Square108,r2Square109,r2Square110,r2Square111,r2Square112,r2Square113] := by
  rw [← profilesStartingFast_eq]
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
set_option profiler true in
theorem r2SquareChunk4_eq : profilesStarting false r2SquareStart4 = [r2Square114] := by
  rw [← profilesStartingFast_eq]
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
set_option profiler true in
theorem r2SquareChunk5_eq : profilesStarting false r2SquareStart5 = [r2Square115] := by
  rw [← profilesStartingFast_eq]
  decide +kernel

end CurvedDudeney.Epsilon
