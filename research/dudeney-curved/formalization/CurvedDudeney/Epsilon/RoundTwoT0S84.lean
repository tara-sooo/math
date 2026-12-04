import CurvedDudeney.Epsilon.RoundTwoCheckBase

set_option autoImplicit false
namespace CurvedDudeney.Epsilon

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
set_option profiler true in
theorem r2Checked_0_84 : (Delta.modelsFor r2Triangle0 r2Square84).all fastCheckModel = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
set_option profiler true in
theorem r2Checked_0_85 : (Delta.modelsFor r2Triangle0 r2Square85).all fastCheckModel = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
set_option profiler true in
theorem r2Checked_0_86_part0 : (((Delta.modelsFor r2Triangle0 r2Square86)).take 5).all fastCheckModel = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
set_option profiler true in
theorem r2Checked_0_86_part1 : (((Delta.modelsFor r2Triangle0 r2Square86)).drop 5).all fastCheckModel = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem r2Checked_0_86 : (Delta.modelsFor r2Triangle0 r2Square86).all fastCheckModel = true :=
  checked_append fastCheckModel ((Delta.modelsFor r2Triangle0 r2Square86)) 5 r2Checked_0_86_part0 (r2Checked_0_86_part1)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
set_option profiler true in
theorem r2Checked_0_87 : (Delta.modelsFor r2Triangle0 r2Square87).all fastCheckModel = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
set_option profiler true in
theorem r2Checked_0_88_part0 : (((Delta.modelsFor r2Triangle0 r2Square88)).take 5).all fastCheckModel = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
set_option profiler true in
theorem r2Checked_0_88_part1 : (((Delta.modelsFor r2Triangle0 r2Square88)).drop 5).all fastCheckModel = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem r2Checked_0_88 : (Delta.modelsFor r2Triangle0 r2Square88).all fastCheckModel = true :=
  checked_append fastCheckModel ((Delta.modelsFor r2Triangle0 r2Square88)) 5 r2Checked_0_88_part0 (r2Checked_0_88_part1)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
set_option profiler true in
theorem r2Checked_0_89_part0 : (((Delta.modelsFor r2Triangle0 r2Square89)).take 5).all fastCheckModel = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
set_option profiler true in
theorem r2Checked_0_89_part1 : (((Delta.modelsFor r2Triangle0 r2Square89)).drop 5).all fastCheckModel = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem r2Checked_0_89 : (Delta.modelsFor r2Triangle0 r2Square89).all fastCheckModel = true :=
  checked_append fastCheckModel ((Delta.modelsFor r2Triangle0 r2Square89)) 5 r2Checked_0_89_part0 (r2Checked_0_89_part1)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
set_option profiler true in
theorem r2Checked_0_90_part0 : (((Delta.modelsFor r2Triangle0 r2Square90)).take 5).all fastCheckModel = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
set_option profiler true in
theorem r2Checked_0_90_part1 : ((((Delta.modelsFor r2Triangle0 r2Square90)).drop 5).take 5).all fastCheckModel = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
set_option profiler true in
theorem r2Checked_0_90_part2 : (((((Delta.modelsFor r2Triangle0 r2Square90)).drop 5).drop 5).take 5).all fastCheckModel = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
set_option profiler true in
theorem r2Checked_0_90_part3 : ((((((Delta.modelsFor r2Triangle0 r2Square90)).drop 5).drop 5).drop 5).take 5).all fastCheckModel = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
set_option profiler true in
theorem r2Checked_0_90_part4 : (((((((Delta.modelsFor r2Triangle0 r2Square90)).drop 5).drop 5).drop 5).drop 5).take 5).all fastCheckModel = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
set_option profiler true in
theorem r2Checked_0_90_part5 : (((((((Delta.modelsFor r2Triangle0 r2Square90)).drop 5).drop 5).drop 5).drop 5).drop 5).all fastCheckModel = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem r2Checked_0_90 : (Delta.modelsFor r2Triangle0 r2Square90).all fastCheckModel = true :=
  checked_append fastCheckModel ((Delta.modelsFor r2Triangle0 r2Square90)) 5 r2Checked_0_90_part0 (checked_append fastCheckModel (((Delta.modelsFor r2Triangle0 r2Square90)).drop 5) 5 r2Checked_0_90_part1 (checked_append fastCheckModel ((((Delta.modelsFor r2Triangle0 r2Square90)).drop 5).drop 5) 5 r2Checked_0_90_part2 (checked_append fastCheckModel (((((Delta.modelsFor r2Triangle0 r2Square90)).drop 5).drop 5).drop 5) 5 r2Checked_0_90_part3 (checked_append fastCheckModel ((((((Delta.modelsFor r2Triangle0 r2Square90)).drop 5).drop 5).drop 5).drop 5) 5 r2Checked_0_90_part4 (r2Checked_0_90_part5)))))

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
set_option profiler true in
theorem r2Checked_0_91_part0 : (((Delta.modelsFor r2Triangle0 r2Square91)).take 5).all fastCheckModel = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
set_option profiler true in
theorem r2Checked_0_91_part1 : (((Delta.modelsFor r2Triangle0 r2Square91)).drop 5).all fastCheckModel = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem r2Checked_0_91 : (Delta.modelsFor r2Triangle0 r2Square91).all fastCheckModel = true :=
  checked_append fastCheckModel ((Delta.modelsFor r2Triangle0 r2Square91)) 5 r2Checked_0_91_part0 (r2Checked_0_91_part1)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
set_option profiler true in
theorem r2Checked_0_92 : (Delta.modelsFor r2Triangle0 r2Square92).all fastCheckModel = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
set_option profiler true in
theorem r2Checked_0_93 : (Delta.modelsFor r2Triangle0 r2Square93).all fastCheckModel = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
set_option profiler true in
theorem r2Checked_0_94_part0 : (((Delta.modelsFor r2Triangle0 r2Square94)).take 5).all fastCheckModel = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
set_option profiler true in
theorem r2Checked_0_94_part1 : (((Delta.modelsFor r2Triangle0 r2Square94)).drop 5).all fastCheckModel = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem r2Checked_0_94 : (Delta.modelsFor r2Triangle0 r2Square94).all fastCheckModel = true :=
  checked_append fastCheckModel ((Delta.modelsFor r2Triangle0 r2Square94)) 5 r2Checked_0_94_part0 (r2Checked_0_94_part1)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
set_option profiler true in
theorem r2Checked_0_95 : (Delta.modelsFor r2Triangle0 r2Square95).all fastCheckModel = true := by decide +kernel

def r2SChunk0_84 : List Delta.Profile := [r2Square84,r2Square85,r2Square86,r2Square87,r2Square88,r2Square89,r2Square90,r2Square91,r2Square92,r2Square93,r2Square94,r2Square95]
set_option maxHeartbeats 0 in
theorem r2T0S84_checked : (r2SChunk0_84.flatMap (Delta.modelsFor r2Triangle0)).all fastCheckModel = true := by
  simp only [List.all_flatMap,r2SChunk0_84,List.all_cons,List.all_nil,Bool.true_and,r2Checked_0_84,
    r2Checked_0_85,
    r2Checked_0_86,
    r2Checked_0_87,
    r2Checked_0_88,
    r2Checked_0_89,
    r2Checked_0_90,
    r2Checked_0_91,
    r2Checked_0_92,
    r2Checked_0_93,
    r2Checked_0_94,
    r2Checked_0_95]

end CurvedDudeney.Epsilon
