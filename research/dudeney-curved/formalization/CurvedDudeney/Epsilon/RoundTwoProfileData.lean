import CurvedDudeney.Epsilon.RoundTwoProfileTriangle
import CurvedDudeney.Epsilon.RoundTwoProfileSquare0
import CurvedDudeney.Epsilon.RoundTwoProfileSquare1
import CurvedDudeney.Epsilon.RoundTwoProfileSquare2
import CurvedDudeney.Epsilon.RoundTwoProfileSquare3
import CurvedDudeney.Epsilon.RoundTwoProfileSquare4
import CurvedDudeney.Epsilon.RoundTwoProfileSquare5

set_option autoImplicit false
namespace CurvedDudeney.Epsilon

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem fastProfiles_false_eq : fastProfiles false = r2SquareProfiles := by
  rw [fastProfiles_split,r2SquareStarts_eq]
  simp only [r2SquareStarts,List.flatMap_cons,List.flatMap_nil,r2SquareChunk0_eq,
    r2SquareChunk1_eq,
    r2SquareChunk2_eq,
    r2SquareChunk3_eq,
    r2SquareChunk4_eq,
    r2SquareChunk5_eq,
    r2SquareChunk6_eq,
    r2SquareChunk7_eq,
    r2SquareChunk8_eq,
    r2SquareChunk9_eq,
    r2SquareChunk10_eq,
    r2SquareChunk11_eq,
    r2SquareChunk12_eq,
    r2SquareChunk13_eq,
    r2SquareChunk14_eq,
    r2SquareChunk15_eq,
    r2SquareChunk16_eq,
    r2SquareChunk17_eq,
    r2SquareChunk18_eq,
    r2SquareChunk19_eq,
    r2SquareChunk20_eq,
    r2SquareChunk21_eq,
    r2SquareChunk22_eq,r2SquareProfiles]
  rfl

#print axioms fastProfiles_false_eq

end CurvedDudeney.Epsilon
