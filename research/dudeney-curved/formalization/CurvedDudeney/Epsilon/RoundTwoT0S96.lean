import CurvedDudeney.Epsilon.RoundTwoCheckBase

set_option autoImplicit false
namespace CurvedDudeney.Epsilon

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
set_option profiler true in
theorem r2Checked_0_96 : (Delta.modelsFor r2Triangle0 r2Square96).all fastCheckModel = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
set_option profiler true in
theorem r2Checked_0_97 : (Delta.modelsFor r2Triangle0 r2Square97).all fastCheckModel = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
set_option profiler true in
theorem r2Checked_0_98_part0 : (((Delta.modelsFor r2Triangle0 r2Square98)).take 5).all fastCheckModel = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
set_option profiler true in
theorem r2Checked_0_98_part1 : (((Delta.modelsFor r2Triangle0 r2Square98)).drop 5).all fastCheckModel = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem r2Checked_0_98 : (Delta.modelsFor r2Triangle0 r2Square98).all fastCheckModel = true :=
  checked_append fastCheckModel ((Delta.modelsFor r2Triangle0 r2Square98)) 5 r2Checked_0_98_part0 (r2Checked_0_98_part1)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
set_option profiler true in
theorem r2Checked_0_99 : (Delta.modelsFor r2Triangle0 r2Square99).all fastCheckModel = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
set_option profiler true in
theorem r2Checked_0_100_part0 : (((Delta.modelsFor r2Triangle0 r2Square100)).take 5).all fastCheckModel = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
set_option profiler true in
theorem r2Checked_0_100_part1 : (((Delta.modelsFor r2Triangle0 r2Square100)).drop 5).all fastCheckModel = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem r2Checked_0_100 : (Delta.modelsFor r2Triangle0 r2Square100).all fastCheckModel = true :=
  checked_append fastCheckModel ((Delta.modelsFor r2Triangle0 r2Square100)) 5 r2Checked_0_100_part0 (r2Checked_0_100_part1)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
set_option profiler true in
theorem r2Checked_0_101 : (Delta.modelsFor r2Triangle0 r2Square101).all fastCheckModel = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
set_option profiler true in
theorem r2Checked_0_102_part0 : (((Delta.modelsFor r2Triangle0 r2Square102)).take 5).all fastCheckModel = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
set_option profiler true in
theorem r2Checked_0_102_part1 : ((((Delta.modelsFor r2Triangle0 r2Square102)).drop 5).take 5).all fastCheckModel = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
set_option profiler true in
theorem r2Checked_0_102_part2 : ((((Delta.modelsFor r2Triangle0 r2Square102)).drop 5).drop 5).all fastCheckModel = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem r2Checked_0_102 : (Delta.modelsFor r2Triangle0 r2Square102).all fastCheckModel = true :=
  checked_append fastCheckModel ((Delta.modelsFor r2Triangle0 r2Square102)) 5 r2Checked_0_102_part0 (checked_append fastCheckModel (((Delta.modelsFor r2Triangle0 r2Square102)).drop 5) 5 r2Checked_0_102_part1 (r2Checked_0_102_part2))

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
set_option profiler true in
theorem r2Checked_0_103 : (Delta.modelsFor r2Triangle0 r2Square103).all fastCheckModel = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
set_option profiler true in
theorem r2Checked_0_104_part0 : (((Delta.modelsFor r2Triangle0 r2Square104)).take 5).all fastCheckModel = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
set_option profiler true in
theorem r2Checked_0_104_part1 : (((Delta.modelsFor r2Triangle0 r2Square104)).drop 5).all fastCheckModel = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem r2Checked_0_104 : (Delta.modelsFor r2Triangle0 r2Square104).all fastCheckModel = true :=
  checked_append fastCheckModel ((Delta.modelsFor r2Triangle0 r2Square104)) 5 r2Checked_0_104_part0 (r2Checked_0_104_part1)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
set_option profiler true in
theorem r2Checked_0_105_part0 : (((Delta.modelsFor r2Triangle0 r2Square105)).take 5).all fastCheckModel = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
set_option profiler true in
theorem r2Checked_0_105_part1 : (((Delta.modelsFor r2Triangle0 r2Square105)).drop 5).all fastCheckModel = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem r2Checked_0_105 : (Delta.modelsFor r2Triangle0 r2Square105).all fastCheckModel = true :=
  checked_append fastCheckModel ((Delta.modelsFor r2Triangle0 r2Square105)) 5 r2Checked_0_105_part0 (r2Checked_0_105_part1)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
set_option profiler true in
theorem r2Checked_0_106 : (Delta.modelsFor r2Triangle0 r2Square106).all fastCheckModel = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
set_option profiler true in
theorem r2Checked_0_107_part0 : (((Delta.modelsFor r2Triangle0 r2Square107)).take 5).all fastCheckModel = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
set_option profiler true in
theorem r2Checked_0_107_part1 : (((Delta.modelsFor r2Triangle0 r2Square107)).drop 5).all fastCheckModel = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem r2Checked_0_107 : (Delta.modelsFor r2Triangle0 r2Square107).all fastCheckModel = true :=
  checked_append fastCheckModel ((Delta.modelsFor r2Triangle0 r2Square107)) 5 r2Checked_0_107_part0 (r2Checked_0_107_part1)

def r2SChunk0_96 : List Delta.Profile := [r2Square96,r2Square97,r2Square98,r2Square99,r2Square100,r2Square101,r2Square102,r2Square103,r2Square104,r2Square105,r2Square106,r2Square107]
set_option maxHeartbeats 0 in
theorem r2T0S96_checked : (r2SChunk0_96.flatMap (Delta.modelsFor r2Triangle0)).all fastCheckModel = true := by
  simp only [List.all_flatMap,r2SChunk0_96,List.all_cons,List.all_nil,Bool.true_and,r2Checked_0_96,
    r2Checked_0_97,
    r2Checked_0_98,
    r2Checked_0_99,
    r2Checked_0_100,
    r2Checked_0_101,
    r2Checked_0_102,
    r2Checked_0_103,
    r2Checked_0_104,
    r2Checked_0_105,
    r2Checked_0_106,
    r2Checked_0_107]

end CurvedDudeney.Epsilon
