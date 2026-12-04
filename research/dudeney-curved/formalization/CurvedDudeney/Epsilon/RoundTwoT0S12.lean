import CurvedDudeney.Epsilon.RoundTwoCheckBase

set_option autoImplicit false
namespace CurvedDudeney.Epsilon

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
set_option profiler true in
theorem r2Checked_0_12_part0 : (((Delta.modelsFor r2Triangle0 r2Square12)).take 5).all fastCheckModel = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
set_option profiler true in
theorem r2Checked_0_12_part1 : (((Delta.modelsFor r2Triangle0 r2Square12)).drop 5).all fastCheckModel = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem r2Checked_0_12 : (Delta.modelsFor r2Triangle0 r2Square12).all fastCheckModel = true :=
  checked_append fastCheckModel ((Delta.modelsFor r2Triangle0 r2Square12)) 5 r2Checked_0_12_part0 (r2Checked_0_12_part1)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
set_option profiler true in
theorem r2Checked_0_13_part0 : (((Delta.modelsFor r2Triangle0 r2Square13)).take 5).all fastCheckModel = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
set_option profiler true in
theorem r2Checked_0_13_part1 : (((Delta.modelsFor r2Triangle0 r2Square13)).drop 5).all fastCheckModel = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem r2Checked_0_13 : (Delta.modelsFor r2Triangle0 r2Square13).all fastCheckModel = true :=
  checked_append fastCheckModel ((Delta.modelsFor r2Triangle0 r2Square13)) 5 r2Checked_0_13_part0 (r2Checked_0_13_part1)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
set_option profiler true in
theorem r2Checked_0_14 : (Delta.modelsFor r2Triangle0 r2Square14).all fastCheckModel = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
set_option profiler true in
theorem r2Checked_0_15 : (Delta.modelsFor r2Triangle0 r2Square15).all fastCheckModel = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
set_option profiler true in
theorem r2Checked_0_16 : (Delta.modelsFor r2Triangle0 r2Square16).all fastCheckModel = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
set_option profiler true in
theorem r2Checked_0_17_part0 : (((Delta.modelsFor r2Triangle0 r2Square17)).take 5).all fastCheckModel = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
set_option profiler true in
theorem r2Checked_0_17_part1 : (((Delta.modelsFor r2Triangle0 r2Square17)).drop 5).all fastCheckModel = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem r2Checked_0_17 : (Delta.modelsFor r2Triangle0 r2Square17).all fastCheckModel = true :=
  checked_append fastCheckModel ((Delta.modelsFor r2Triangle0 r2Square17)) 5 r2Checked_0_17_part0 (r2Checked_0_17_part1)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
set_option profiler true in
theorem r2Checked_0_18 : (Delta.modelsFor r2Triangle0 r2Square18).all fastCheckModel = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
set_option profiler true in
theorem r2Checked_0_19_part0 : (((Delta.modelsFor r2Triangle0 r2Square19)).take 5).all fastCheckModel = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
set_option profiler true in
theorem r2Checked_0_19_part1 : (((Delta.modelsFor r2Triangle0 r2Square19)).drop 5).all fastCheckModel = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem r2Checked_0_19 : (Delta.modelsFor r2Triangle0 r2Square19).all fastCheckModel = true :=
  checked_append fastCheckModel ((Delta.modelsFor r2Triangle0 r2Square19)) 5 r2Checked_0_19_part0 (r2Checked_0_19_part1)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
set_option profiler true in
theorem r2Checked_0_20_part0 : (((Delta.modelsFor r2Triangle0 r2Square20)).take 5).all fastCheckModel = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
set_option profiler true in
theorem r2Checked_0_20_part1 : ((((Delta.modelsFor r2Triangle0 r2Square20)).drop 5).take 5).all fastCheckModel = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
set_option profiler true in
theorem r2Checked_0_20_part2 : (((((Delta.modelsFor r2Triangle0 r2Square20)).drop 5).drop 5).take 5).all fastCheckModel = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
set_option profiler true in
theorem r2Checked_0_20_part3 : ((((((Delta.modelsFor r2Triangle0 r2Square20)).drop 5).drop 5).drop 5).take 5).all fastCheckModel = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
set_option profiler true in
theorem r2Checked_0_20_part4 : (((((((Delta.modelsFor r2Triangle0 r2Square20)).drop 5).drop 5).drop 5).drop 5).take 5).all fastCheckModel = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
set_option profiler true in
theorem r2Checked_0_20_part5 : (((((((Delta.modelsFor r2Triangle0 r2Square20)).drop 5).drop 5).drop 5).drop 5).drop 5).all fastCheckModel = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem r2Checked_0_20 : (Delta.modelsFor r2Triangle0 r2Square20).all fastCheckModel = true :=
  checked_append fastCheckModel ((Delta.modelsFor r2Triangle0 r2Square20)) 5 r2Checked_0_20_part0 (checked_append fastCheckModel (((Delta.modelsFor r2Triangle0 r2Square20)).drop 5) 5 r2Checked_0_20_part1 (checked_append fastCheckModel ((((Delta.modelsFor r2Triangle0 r2Square20)).drop 5).drop 5) 5 r2Checked_0_20_part2 (checked_append fastCheckModel (((((Delta.modelsFor r2Triangle0 r2Square20)).drop 5).drop 5).drop 5) 5 r2Checked_0_20_part3 (checked_append fastCheckModel ((((((Delta.modelsFor r2Triangle0 r2Square20)).drop 5).drop 5).drop 5).drop 5) 5 r2Checked_0_20_part4 (r2Checked_0_20_part5)))))

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
set_option profiler true in
theorem r2Checked_0_21 : (Delta.modelsFor r2Triangle0 r2Square21).all fastCheckModel = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
set_option profiler true in
theorem r2Checked_0_22_part0 : (((Delta.modelsFor r2Triangle0 r2Square22)).take 5).all fastCheckModel = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
set_option profiler true in
theorem r2Checked_0_22_part1 : (((Delta.modelsFor r2Triangle0 r2Square22)).drop 5).all fastCheckModel = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem r2Checked_0_22 : (Delta.modelsFor r2Triangle0 r2Square22).all fastCheckModel = true :=
  checked_append fastCheckModel ((Delta.modelsFor r2Triangle0 r2Square22)) 5 r2Checked_0_22_part0 (r2Checked_0_22_part1)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
set_option profiler true in
theorem r2Checked_0_23 : (Delta.modelsFor r2Triangle0 r2Square23).all fastCheckModel = true := by decide +kernel

def r2SChunk0_12 : List Delta.Profile := [r2Square12,r2Square13,r2Square14,r2Square15,r2Square16,r2Square17,r2Square18,r2Square19,r2Square20,r2Square21,r2Square22,r2Square23]
set_option maxHeartbeats 0 in
theorem r2T0S12_checked : (r2SChunk0_12.flatMap (Delta.modelsFor r2Triangle0)).all fastCheckModel = true := by
  simp only [List.all_flatMap,r2SChunk0_12,List.all_cons,List.all_nil,Bool.true_and,r2Checked_0_12,
    r2Checked_0_13,
    r2Checked_0_14,
    r2Checked_0_15,
    r2Checked_0_16,
    r2Checked_0_17,
    r2Checked_0_18,
    r2Checked_0_19,
    r2Checked_0_20,
    r2Checked_0_21,
    r2Checked_0_22,
    r2Checked_0_23]

end CurvedDudeney.Epsilon
