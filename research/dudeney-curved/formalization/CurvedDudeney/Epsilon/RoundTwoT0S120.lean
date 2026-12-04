import CurvedDudeney.Epsilon.RoundTwoCheckBase

set_option autoImplicit false
namespace CurvedDudeney.Epsilon

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
set_option profiler true in
theorem r2Checked_0_120_part0 : (((Delta.modelsFor r2Triangle0 r2Square120)).take 5).all fastCheckModel = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
set_option profiler true in
theorem r2Checked_0_120_part1 : ((((Delta.modelsFor r2Triangle0 r2Square120)).drop 5).take 5).all fastCheckModel = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
set_option profiler true in
theorem r2Checked_0_120_part2 : ((((Delta.modelsFor r2Triangle0 r2Square120)).drop 5).drop 5).all fastCheckModel = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem r2Checked_0_120 : (Delta.modelsFor r2Triangle0 r2Square120).all fastCheckModel = true :=
  checked_append fastCheckModel ((Delta.modelsFor r2Triangle0 r2Square120)) 5 r2Checked_0_120_part0 (checked_append fastCheckModel (((Delta.modelsFor r2Triangle0 r2Square120)).drop 5) 5 r2Checked_0_120_part1 (r2Checked_0_120_part2))

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
set_option profiler true in
theorem r2Checked_0_121 : (Delta.modelsFor r2Triangle0 r2Square121).all fastCheckModel = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
set_option profiler true in
theorem r2Checked_0_122 : (Delta.modelsFor r2Triangle0 r2Square122).all fastCheckModel = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
set_option profiler true in
theorem r2Checked_0_123_part0 : (((Delta.modelsFor r2Triangle0 r2Square123)).take 5).all fastCheckModel = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
set_option profiler true in
theorem r2Checked_0_123_part1 : (((Delta.modelsFor r2Triangle0 r2Square123)).drop 5).all fastCheckModel = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem r2Checked_0_123 : (Delta.modelsFor r2Triangle0 r2Square123).all fastCheckModel = true :=
  checked_append fastCheckModel ((Delta.modelsFor r2Triangle0 r2Square123)) 5 r2Checked_0_123_part0 (r2Checked_0_123_part1)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
set_option profiler true in
theorem r2Checked_0_124 : (Delta.modelsFor r2Triangle0 r2Square124).all fastCheckModel = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
set_option profiler true in
theorem r2Checked_0_125 : (Delta.modelsFor r2Triangle0 r2Square125).all fastCheckModel = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
set_option profiler true in
theorem r2Checked_0_126 : (Delta.modelsFor r2Triangle0 r2Square126).all fastCheckModel = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
set_option profiler true in
theorem r2Checked_0_127_part0 : (((Delta.modelsFor r2Triangle0 r2Square127)).take 5).all fastCheckModel = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
set_option profiler true in
theorem r2Checked_0_127_part1 : (((Delta.modelsFor r2Triangle0 r2Square127)).drop 5).all fastCheckModel = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem r2Checked_0_127 : (Delta.modelsFor r2Triangle0 r2Square127).all fastCheckModel = true :=
  checked_append fastCheckModel ((Delta.modelsFor r2Triangle0 r2Square127)) 5 r2Checked_0_127_part0 (r2Checked_0_127_part1)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
set_option profiler true in
theorem r2Checked_0_128 : (Delta.modelsFor r2Triangle0 r2Square128).all fastCheckModel = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
set_option profiler true in
theorem r2Checked_0_129_part0 : (((Delta.modelsFor r2Triangle0 r2Square129)).take 5).all fastCheckModel = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
set_option profiler true in
theorem r2Checked_0_129_part1 : (((Delta.modelsFor r2Triangle0 r2Square129)).drop 5).all fastCheckModel = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem r2Checked_0_129 : (Delta.modelsFor r2Triangle0 r2Square129).all fastCheckModel = true :=
  checked_append fastCheckModel ((Delta.modelsFor r2Triangle0 r2Square129)) 5 r2Checked_0_129_part0 (r2Checked_0_129_part1)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
set_option profiler true in
theorem r2Checked_0_130_part0 : (((Delta.modelsFor r2Triangle0 r2Square130)).take 5).all fastCheckModel = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
set_option profiler true in
theorem r2Checked_0_130_part1 : ((((Delta.modelsFor r2Triangle0 r2Square130)).drop 5).take 5).all fastCheckModel = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
set_option profiler true in
theorem r2Checked_0_130_part2 : ((((Delta.modelsFor r2Triangle0 r2Square130)).drop 5).drop 5).all fastCheckModel = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem r2Checked_0_130 : (Delta.modelsFor r2Triangle0 r2Square130).all fastCheckModel = true :=
  checked_append fastCheckModel ((Delta.modelsFor r2Triangle0 r2Square130)) 5 r2Checked_0_130_part0 (checked_append fastCheckModel (((Delta.modelsFor r2Triangle0 r2Square130)).drop 5) 5 r2Checked_0_130_part1 (r2Checked_0_130_part2))

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
set_option profiler true in
theorem r2Checked_0_131 : (Delta.modelsFor r2Triangle0 r2Square131).all fastCheckModel = true := by decide +kernel

def r2SChunk0_120 : List Delta.Profile := [r2Square120,r2Square121,r2Square122,r2Square123,r2Square124,r2Square125,r2Square126,r2Square127,r2Square128,r2Square129,r2Square130,r2Square131]
set_option maxHeartbeats 0 in
theorem r2T0S120_checked : (r2SChunk0_120.flatMap (Delta.modelsFor r2Triangle0)).all fastCheckModel = true := by
  simp only [List.all_flatMap,r2SChunk0_120,List.all_cons,List.all_nil,Bool.true_and,r2Checked_0_120,
    r2Checked_0_121,
    r2Checked_0_122,
    r2Checked_0_123,
    r2Checked_0_124,
    r2Checked_0_125,
    r2Checked_0_126,
    r2Checked_0_127,
    r2Checked_0_128,
    r2Checked_0_129,
    r2Checked_0_130,
    r2Checked_0_131]

end CurvedDudeney.Epsilon
