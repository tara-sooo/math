import CurvedDudeney.Epsilon.RoundTwoProfileLiterals
import CurvedDudeney.Epsilon.FastOwnerUniverse

set_option autoImplicit false
namespace CurvedDudeney.Epsilon

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
set_option profiler true in
theorem r2SquareChunk1_eq : profilesStarting false r2SquareStart1 = [r2Square48,r2Square49,r2Square50,r2Square51,r2Square52,r2Square53,r2Square54,r2Square55,r2Square56,r2Square57,r2Square58,r2Square59,r2Square60,r2Square61,r2Square62,r2Square63,r2Square64,r2Square65,r2Square66,r2Square67,r2Square68,r2Square69,r2Square70,r2Square71,r2Square72,r2Square73,r2Square74,r2Square75,r2Square76,r2Square77,r2Square78,r2Square79,r2Square80,r2Square81,r2Square82,r2Square83,r2Square84,r2Square85,r2Square86,r2Square87,r2Square88,r2Square89] := by
  rw [← profilesStartingFast_eq]
  decide +kernel

end CurvedDudeney.Epsilon
