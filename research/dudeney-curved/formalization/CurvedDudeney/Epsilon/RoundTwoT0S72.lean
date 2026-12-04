import CurvedDudeney.Epsilon.RoundTwoCheckBase

set_option autoImplicit false
namespace CurvedDudeney.Epsilon

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
set_option profiler true in
theorem r2Checked_0_72 : (Delta.modelsFor r2Triangle0 r2Square72).all fastCheckModel = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
set_option profiler true in
theorem r2Checked_0_73 : (Delta.modelsFor r2Triangle0 r2Square73).all fastCheckModel = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
set_option profiler true in
theorem r2Checked_0_74_part0 : (((Delta.modelsFor r2Triangle0 r2Square74)).take 5).all fastCheckModel = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
set_option profiler true in
theorem r2Checked_0_74_part1 : ((((Delta.modelsFor r2Triangle0 r2Square74)).drop 5).take 5).all fastCheckModel = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
set_option profiler true in
theorem r2Checked_0_74_part2 : ((((Delta.modelsFor r2Triangle0 r2Square74)).drop 5).drop 5).all fastCheckModel = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem r2Checked_0_74 : (Delta.modelsFor r2Triangle0 r2Square74).all fastCheckModel = true :=
  checked_append fastCheckModel ((Delta.modelsFor r2Triangle0 r2Square74)) 5 r2Checked_0_74_part0 (checked_append fastCheckModel (((Delta.modelsFor r2Triangle0 r2Square74)).drop 5) 5 r2Checked_0_74_part1 (r2Checked_0_74_part2))

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
set_option profiler true in
theorem r2Checked_0_75_part0 : (((Delta.modelsFor r2Triangle0 r2Square75)).take 5).all fastCheckModel = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
set_option profiler true in
theorem r2Checked_0_75_part1 : (((Delta.modelsFor r2Triangle0 r2Square75)).drop 5).all fastCheckModel = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem r2Checked_0_75 : (Delta.modelsFor r2Triangle0 r2Square75).all fastCheckModel = true :=
  checked_append fastCheckModel ((Delta.modelsFor r2Triangle0 r2Square75)) 5 r2Checked_0_75_part0 (r2Checked_0_75_part1)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
set_option profiler true in
theorem r2Checked_0_76 : (Delta.modelsFor r2Triangle0 r2Square76).all fastCheckModel = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
set_option profiler true in
theorem r2Checked_0_77_part0 : (((Delta.modelsFor r2Triangle0 r2Square77)).take 5).all fastCheckModel = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
set_option profiler true in
theorem r2Checked_0_77_part1 : (((Delta.modelsFor r2Triangle0 r2Square77)).drop 5).all fastCheckModel = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem r2Checked_0_77 : (Delta.modelsFor r2Triangle0 r2Square77).all fastCheckModel = true :=
  checked_append fastCheckModel ((Delta.modelsFor r2Triangle0 r2Square77)) 5 r2Checked_0_77_part0 (r2Checked_0_77_part1)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
set_option profiler true in
theorem r2Checked_0_78_part0 : (((Delta.modelsFor r2Triangle0 r2Square78)).take 5).all fastCheckModel = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
set_option profiler true in
theorem r2Checked_0_78_part1 : (((Delta.modelsFor r2Triangle0 r2Square78)).drop 5).all fastCheckModel = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem r2Checked_0_78 : (Delta.modelsFor r2Triangle0 r2Square78).all fastCheckModel = true :=
  checked_append fastCheckModel ((Delta.modelsFor r2Triangle0 r2Square78)) 5 r2Checked_0_78_part0 (r2Checked_0_78_part1)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
set_option profiler true in
theorem r2Checked_0_79 : (Delta.modelsFor r2Triangle0 r2Square79).all fastCheckModel = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
set_option profiler true in
theorem r2Checked_0_80_part0 : (((Delta.modelsFor r2Triangle0 r2Square80)).take 5).all fastCheckModel = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
set_option profiler true in
theorem r2Checked_0_80_part1 : (((Delta.modelsFor r2Triangle0 r2Square80)).drop 5).all fastCheckModel = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem r2Checked_0_80 : (Delta.modelsFor r2Triangle0 r2Square80).all fastCheckModel = true :=
  checked_append fastCheckModel ((Delta.modelsFor r2Triangle0 r2Square80)) 5 r2Checked_0_80_part0 (r2Checked_0_80_part1)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
set_option profiler true in
theorem r2Checked_0_81 : (Delta.modelsFor r2Triangle0 r2Square81).all fastCheckModel = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
set_option profiler true in
theorem r2Checked_0_82_part0 : (((Delta.modelsFor r2Triangle0 r2Square82)).take 5).all fastCheckModel = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
set_option profiler true in
theorem r2Checked_0_82_part1 : (((Delta.modelsFor r2Triangle0 r2Square82)).drop 5).all fastCheckModel = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem r2Checked_0_82 : (Delta.modelsFor r2Triangle0 r2Square82).all fastCheckModel = true :=
  checked_append fastCheckModel ((Delta.modelsFor r2Triangle0 r2Square82)) 5 r2Checked_0_82_part0 (r2Checked_0_82_part1)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
set_option profiler true in
theorem r2Checked_0_83 : (Delta.modelsFor r2Triangle0 r2Square83).all fastCheckModel = true := by decide +kernel

def r2SChunk0_72 : List Delta.Profile := [r2Square72,r2Square73,r2Square74,r2Square75,r2Square76,r2Square77,r2Square78,r2Square79,r2Square80,r2Square81,r2Square82,r2Square83]
set_option maxHeartbeats 0 in
theorem r2T0S72_checked : (r2SChunk0_72.flatMap (Delta.modelsFor r2Triangle0)).all fastCheckModel = true := by
  simp only [List.all_flatMap,r2SChunk0_72,List.all_cons,List.all_nil,Bool.true_and,r2Checked_0_72,
    r2Checked_0_73,
    r2Checked_0_74,
    r2Checked_0_75,
    r2Checked_0_76,
    r2Checked_0_77,
    r2Checked_0_78,
    r2Checked_0_79,
    r2Checked_0_80,
    r2Checked_0_81,
    r2Checked_0_82,
    r2Checked_0_83]

end CurvedDudeney.Epsilon
