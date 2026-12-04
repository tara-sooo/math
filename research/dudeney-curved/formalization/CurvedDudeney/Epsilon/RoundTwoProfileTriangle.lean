import CurvedDudeney.Epsilon.RoundTwoProfileLiterals
import CurvedDudeney.Epsilon.FastOwnerUniverse

set_option autoImplicit false
namespace CurvedDudeney.Epsilon

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem r2TriangleStarts_eq : Delta.sideOptions true = r2TriangleStarts := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
set_option profiler true in
theorem r2TriangleChunk0_eq : profilesStarting true r2TriangleStart0 = [r2Triangle0,r2Triangle1,r2Triangle2,r2Triangle3,r2Triangle4] := by
  rw [← profilesStartingFast_eq]
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
set_option profiler true in
theorem r2TriangleChunk1_eq : profilesStarting true r2TriangleStart1 = [r2Triangle5] := by
  rw [← profilesStartingFast_eq]
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
set_option profiler true in
theorem r2TriangleChunk2_eq : profilesStarting true r2TriangleStart2 = [r2Triangle6] := by
  rw [← profilesStartingFast_eq]
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
set_option profiler true in
theorem r2TriangleChunk3_eq : profilesStarting true r2TriangleStart3 = [] := by
  rw [← profilesStartingFast_eq]
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
set_option profiler true in
theorem r2TriangleChunk4_eq : profilesStarting true r2TriangleStart4 = [] := by
  rw [← profilesStartingFast_eq]
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
set_option profiler true in
theorem r2TriangleChunk5_eq : profilesStarting true r2TriangleStart5 = [] := by
  rw [← profilesStartingFast_eq]
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
set_option profiler true in
theorem r2TriangleChunk6_eq : profilesStarting true r2TriangleStart6 = [] := by
  rw [← profilesStartingFast_eq]
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
set_option profiler true in
theorem r2TriangleChunk7_eq : profilesStarting true r2TriangleStart7 = [] := by
  rw [← profilesStartingFast_eq]
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
set_option profiler true in
theorem r2TriangleChunk8_eq : profilesStarting true r2TriangleStart8 = [] := by
  rw [← profilesStartingFast_eq]
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
set_option profiler true in
theorem r2TriangleChunk9_eq : profilesStarting true r2TriangleStart9 = [] := by
  rw [← profilesStartingFast_eq]
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
set_option profiler true in
theorem r2TriangleChunk10_eq : profilesStarting true r2TriangleStart10 = [] := by
  rw [← profilesStartingFast_eq]
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem fastProfiles_true_eq : fastProfiles true = r2TriangleProfiles := by
  rw [fastProfiles_split,r2TriangleStarts_eq]
  simp only [r2TriangleStarts,List.flatMap_cons,List.flatMap_nil,r2TriangleChunk0_eq,
    r2TriangleChunk1_eq,
    r2TriangleChunk2_eq,
    r2TriangleChunk3_eq,
    r2TriangleChunk4_eq,
    r2TriangleChunk5_eq,
    r2TriangleChunk6_eq,
    r2TriangleChunk7_eq,
    r2TriangleChunk8_eq,
    r2TriangleChunk9_eq,
    r2TriangleChunk10_eq,r2TriangleProfiles]
  rfl

#print axioms fastProfiles_true_eq

end CurvedDudeney.Epsilon
