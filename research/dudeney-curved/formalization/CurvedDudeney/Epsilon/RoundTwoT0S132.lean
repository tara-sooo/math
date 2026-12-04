import CurvedDudeney.Epsilon.RoundTwoCheckBase

set_option autoImplicit false
namespace CurvedDudeney.Epsilon

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
set_option profiler true in
theorem r2Checked_0_132 : (Delta.modelsFor r2Triangle0 r2Square132).all fastCheckModel = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
set_option profiler true in
theorem r2Checked_0_133 : (Delta.modelsFor r2Triangle0 r2Square133).all fastCheckModel = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
set_option profiler true in
theorem r2Checked_0_134 : (Delta.modelsFor r2Triangle0 r2Square134).all fastCheckModel = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
set_option profiler true in
theorem r2Checked_0_135_part0 : (((Delta.modelsFor r2Triangle0 r2Square135)).take 5).all fastCheckModel = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
set_option profiler true in
theorem r2Checked_0_135_part1 : (((Delta.modelsFor r2Triangle0 r2Square135)).drop 5).all fastCheckModel = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem r2Checked_0_135 : (Delta.modelsFor r2Triangle0 r2Square135).all fastCheckModel = true :=
  checked_append fastCheckModel ((Delta.modelsFor r2Triangle0 r2Square135)) 5 r2Checked_0_135_part0 (r2Checked_0_135_part1)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
set_option profiler true in
theorem r2Checked_0_136 : (Delta.modelsFor r2Triangle0 r2Square136).all fastCheckModel = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
set_option profiler true in
theorem r2Checked_0_137 : (Delta.modelsFor r2Triangle0 r2Square137).all fastCheckModel = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
set_option profiler true in
theorem r2Checked_0_138_part0 : (((Delta.modelsFor r2Triangle0 r2Square138)).take 5).all fastCheckModel = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
set_option profiler true in
theorem r2Checked_0_138_part1 : (((Delta.modelsFor r2Triangle0 r2Square138)).drop 5).all fastCheckModel = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem r2Checked_0_138 : (Delta.modelsFor r2Triangle0 r2Square138).all fastCheckModel = true :=
  checked_append fastCheckModel ((Delta.modelsFor r2Triangle0 r2Square138)) 5 r2Checked_0_138_part0 (r2Checked_0_138_part1)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
set_option profiler true in
theorem r2Checked_0_139_part0 : (((Delta.modelsFor r2Triangle0 r2Square139)).take 5).all fastCheckModel = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
set_option profiler true in
theorem r2Checked_0_139_part1 : (((Delta.modelsFor r2Triangle0 r2Square139)).drop 5).all fastCheckModel = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem r2Checked_0_139 : (Delta.modelsFor r2Triangle0 r2Square139).all fastCheckModel = true :=
  checked_append fastCheckModel ((Delta.modelsFor r2Triangle0 r2Square139)) 5 r2Checked_0_139_part0 (r2Checked_0_139_part1)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
set_option profiler true in
theorem r2Checked_0_140 : (Delta.modelsFor r2Triangle0 r2Square140).all fastCheckModel = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
set_option profiler true in
theorem r2Checked_0_141_part0 : (((Delta.modelsFor r2Triangle0 r2Square141)).take 5).all fastCheckModel = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
set_option profiler true in
theorem r2Checked_0_141_part1 : (((Delta.modelsFor r2Triangle0 r2Square141)).drop 5).all fastCheckModel = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem r2Checked_0_141 : (Delta.modelsFor r2Triangle0 r2Square141).all fastCheckModel = true :=
  checked_append fastCheckModel ((Delta.modelsFor r2Triangle0 r2Square141)) 5 r2Checked_0_141_part0 (r2Checked_0_141_part1)

def r2SChunk0_132 : List Delta.Profile := [r2Square132,r2Square133,r2Square134,r2Square135,r2Square136,r2Square137,r2Square138,r2Square139,r2Square140,r2Square141]
set_option maxHeartbeats 0 in
theorem r2T0S132_checked : (r2SChunk0_132.flatMap (Delta.modelsFor r2Triangle0)).all fastCheckModel = true := by
  simp only [List.all_flatMap,r2SChunk0_132,List.all_cons,List.all_nil,Bool.true_and,r2Checked_0_132,
    r2Checked_0_133,
    r2Checked_0_134,
    r2Checked_0_135,
    r2Checked_0_136,
    r2Checked_0_137,
    r2Checked_0_138,
    r2Checked_0_139,
    r2Checked_0_140,
    r2Checked_0_141]

end CurvedDudeney.Epsilon
