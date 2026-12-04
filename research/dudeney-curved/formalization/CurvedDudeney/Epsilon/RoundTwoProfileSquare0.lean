import CurvedDudeney.Epsilon.RoundTwoProfileLiterals
import CurvedDudeney.Epsilon.FastOwnerUniverse

set_option autoImplicit false
namespace CurvedDudeney.Epsilon

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem r2SquareStarts_eq : Delta.sideOptions false = r2SquareStarts := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
set_option profiler true in
theorem r2SquareChunk0_eq : profilesStarting false r2SquareStart0 = [r2Square0,r2Square1,r2Square2,r2Square3,r2Square4,r2Square5,r2Square6,r2Square7,r2Square8,r2Square9,r2Square10,r2Square11,r2Square12,r2Square13,r2Square14,r2Square15,r2Square16,r2Square17,r2Square18,r2Square19,r2Square20,r2Square21,r2Square22,r2Square23,r2Square24,r2Square25,r2Square26,r2Square27,r2Square28,r2Square29,r2Square30,r2Square31,r2Square32,r2Square33,r2Square34,r2Square35,r2Square36,r2Square37,r2Square38,r2Square39,r2Square40,r2Square41,r2Square42,r2Square43,r2Square44,r2Square45,r2Square46,r2Square47] := by
  rw [← profilesStartingFast_eq]
  decide +kernel

end CurvedDudeney.Epsilon
