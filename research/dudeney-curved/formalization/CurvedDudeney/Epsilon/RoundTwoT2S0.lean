import CurvedDudeney.Epsilon.RoundTwoCheckBase

set_option autoImplicit false
namespace CurvedDudeney.Epsilon

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
set_option profiler true in
theorem r2Checked_2_0_part0 : (((Delta.modelsFor r2Triangle2 r2Square0)).take 5).all fastCheckModel = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
set_option profiler true in
theorem r2Checked_2_0_part1 : (((Delta.modelsFor r2Triangle2 r2Square0)).drop 5).all fastCheckModel = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem r2Checked_2_0 : (Delta.modelsFor r2Triangle2 r2Square0).all fastCheckModel = true :=
  checked_append fastCheckModel ((Delta.modelsFor r2Triangle2 r2Square0)) 5 r2Checked_2_0_part0 (r2Checked_2_0_part1)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
set_option profiler true in
theorem r2Checked_2_1 : (Delta.modelsFor r2Triangle2 r2Square1).all fastCheckModel = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
set_option profiler true in
theorem r2Checked_2_2 : (Delta.modelsFor r2Triangle2 r2Square2).all fastCheckModel = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
set_option profiler true in
theorem r2Checked_2_3 : (Delta.modelsFor r2Triangle2 r2Square3).all fastCheckModel = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
set_option profiler true in
theorem r2Checked_2_4 : (Delta.modelsFor r2Triangle2 r2Square4).all fastCheckModel = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
set_option profiler true in
theorem r2Checked_2_5 : (Delta.modelsFor r2Triangle2 r2Square5).all fastCheckModel = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
set_option profiler true in
theorem r2Checked_2_6_part0 : (((Delta.modelsFor r2Triangle2 r2Square6)).take 5).all fastCheckModel = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
set_option profiler true in
theorem r2Checked_2_6_part1 : (((Delta.modelsFor r2Triangle2 r2Square6)).drop 5).all fastCheckModel = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem r2Checked_2_6 : (Delta.modelsFor r2Triangle2 r2Square6).all fastCheckModel = true :=
  checked_append fastCheckModel ((Delta.modelsFor r2Triangle2 r2Square6)) 5 r2Checked_2_6_part0 (r2Checked_2_6_part1)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
set_option profiler true in
theorem r2Checked_2_7 : (Delta.modelsFor r2Triangle2 r2Square7).all fastCheckModel = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
set_option profiler true in
theorem r2Checked_2_8 : (Delta.modelsFor r2Triangle2 r2Square8).all fastCheckModel = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
set_option profiler true in
theorem r2Checked_2_9 : (Delta.modelsFor r2Triangle2 r2Square9).all fastCheckModel = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
set_option profiler true in
theorem r2Checked_2_10 : (Delta.modelsFor r2Triangle2 r2Square10).all fastCheckModel = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
set_option profiler true in
theorem r2Checked_2_11 : (Delta.modelsFor r2Triangle2 r2Square11).all fastCheckModel = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
set_option profiler true in
theorem r2Checked_2_12 : (Delta.modelsFor r2Triangle2 r2Square12).all fastCheckModel = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
set_option profiler true in
theorem r2Checked_2_13 : (Delta.modelsFor r2Triangle2 r2Square13).all fastCheckModel = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
set_option profiler true in
theorem r2Checked_2_14 : (Delta.modelsFor r2Triangle2 r2Square14).all fastCheckModel = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
set_option profiler true in
theorem r2Checked_2_15_part0 : (((Delta.modelsFor r2Triangle2 r2Square15)).take 5).all fastCheckModel = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
set_option profiler true in
theorem r2Checked_2_15_part1 : (((Delta.modelsFor r2Triangle2 r2Square15)).drop 5).all fastCheckModel = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem r2Checked_2_15 : (Delta.modelsFor r2Triangle2 r2Square15).all fastCheckModel = true :=
  checked_append fastCheckModel ((Delta.modelsFor r2Triangle2 r2Square15)) 5 r2Checked_2_15_part0 (r2Checked_2_15_part1)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
set_option profiler true in
theorem r2Checked_2_16 : (Delta.modelsFor r2Triangle2 r2Square16).all fastCheckModel = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
set_option profiler true in
theorem r2Checked_2_17 : (Delta.modelsFor r2Triangle2 r2Square17).all fastCheckModel = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
set_option profiler true in
theorem r2Checked_2_18 : (Delta.modelsFor r2Triangle2 r2Square18).all fastCheckModel = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
set_option profiler true in
theorem r2Checked_2_19 : (Delta.modelsFor r2Triangle2 r2Square19).all fastCheckModel = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
set_option profiler true in
theorem r2Checked_2_20 : (Delta.modelsFor r2Triangle2 r2Square20).all fastCheckModel = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
set_option profiler true in
theorem r2Checked_2_21 : (Delta.modelsFor r2Triangle2 r2Square21).all fastCheckModel = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
set_option profiler true in
theorem r2Checked_2_22 : (Delta.modelsFor r2Triangle2 r2Square22).all fastCheckModel = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
set_option profiler true in
theorem r2Checked_2_23 : (Delta.modelsFor r2Triangle2 r2Square23).all fastCheckModel = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
set_option profiler true in
theorem r2Checked_2_24 : (Delta.modelsFor r2Triangle2 r2Square24).all fastCheckModel = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
set_option profiler true in
theorem r2Checked_2_25 : (Delta.modelsFor r2Triangle2 r2Square25).all fastCheckModel = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
set_option profiler true in
theorem r2Checked_2_26 : (Delta.modelsFor r2Triangle2 r2Square26).all fastCheckModel = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
set_option profiler true in
theorem r2Checked_2_27 : (Delta.modelsFor r2Triangle2 r2Square27).all fastCheckModel = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
set_option profiler true in
theorem r2Checked_2_28 : (Delta.modelsFor r2Triangle2 r2Square28).all fastCheckModel = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
set_option profiler true in
theorem r2Checked_2_29 : (Delta.modelsFor r2Triangle2 r2Square29).all fastCheckModel = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
set_option profiler true in
theorem r2Checked_2_30 : (Delta.modelsFor r2Triangle2 r2Square30).all fastCheckModel = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
set_option profiler true in
theorem r2Checked_2_31 : (Delta.modelsFor r2Triangle2 r2Square31).all fastCheckModel = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
set_option profiler true in
theorem r2Checked_2_32 : (Delta.modelsFor r2Triangle2 r2Square32).all fastCheckModel = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
set_option profiler true in
theorem r2Checked_2_33 : (Delta.modelsFor r2Triangle2 r2Square33).all fastCheckModel = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
set_option profiler true in
theorem r2Checked_2_34 : (Delta.modelsFor r2Triangle2 r2Square34).all fastCheckModel = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
set_option profiler true in
theorem r2Checked_2_35_part0 : (((Delta.modelsFor r2Triangle2 r2Square35)).take 5).all fastCheckModel = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
set_option profiler true in
theorem r2Checked_2_35_part1 : (((Delta.modelsFor r2Triangle2 r2Square35)).drop 5).all fastCheckModel = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem r2Checked_2_35 : (Delta.modelsFor r2Triangle2 r2Square35).all fastCheckModel = true :=
  checked_append fastCheckModel ((Delta.modelsFor r2Triangle2 r2Square35)) 5 r2Checked_2_35_part0 (r2Checked_2_35_part1)

def r2SChunk2_0 : List Delta.Profile := [r2Square0,r2Square1,r2Square2,r2Square3,r2Square4,r2Square5,r2Square6,r2Square7,r2Square8,r2Square9,r2Square10,r2Square11,r2Square12,r2Square13,r2Square14,r2Square15,r2Square16,r2Square17,r2Square18,r2Square19,r2Square20,r2Square21,r2Square22,r2Square23,r2Square24,r2Square25,r2Square26,r2Square27,r2Square28,r2Square29,r2Square30,r2Square31,r2Square32,r2Square33,r2Square34,r2Square35]
set_option maxHeartbeats 0 in
theorem r2T2S0_checked : (r2SChunk2_0.flatMap (Delta.modelsFor r2Triangle2)).all fastCheckModel = true := by
  simp only [List.all_flatMap,r2SChunk2_0,List.all_cons,List.all_nil,Bool.true_and,r2Checked_2_0,
    r2Checked_2_1,
    r2Checked_2_2,
    r2Checked_2_3,
    r2Checked_2_4,
    r2Checked_2_5,
    r2Checked_2_6,
    r2Checked_2_7,
    r2Checked_2_8,
    r2Checked_2_9,
    r2Checked_2_10,
    r2Checked_2_11,
    r2Checked_2_12,
    r2Checked_2_13,
    r2Checked_2_14,
    r2Checked_2_15,
    r2Checked_2_16,
    r2Checked_2_17,
    r2Checked_2_18,
    r2Checked_2_19,
    r2Checked_2_20,
    r2Checked_2_21,
    r2Checked_2_22,
    r2Checked_2_23,
    r2Checked_2_24,
    r2Checked_2_25,
    r2Checked_2_26,
    r2Checked_2_27,
    r2Checked_2_28,
    r2Checked_2_29,
    r2Checked_2_30,
    r2Checked_2_31,
    r2Checked_2_32,
    r2Checked_2_33,
    r2Checked_2_34,
    r2Checked_2_35]

end CurvedDudeney.Epsilon
