import CurvedDudeney.Epsilon.RoundTwoCheckBase

set_option autoImplicit false
namespace CurvedDudeney.Epsilon

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
set_option profiler true in
theorem r2Checked_0_36 : (Delta.modelsFor r2Triangle0 r2Square36).all fastCheckModel = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
set_option profiler true in
theorem r2Checked_0_37_part0 : (((Delta.modelsFor r2Triangle0 r2Square37)).take 5).all fastCheckModel = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
set_option profiler true in
theorem r2Checked_0_37_part1 : (((Delta.modelsFor r2Triangle0 r2Square37)).drop 5).all fastCheckModel = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem r2Checked_0_37 : (Delta.modelsFor r2Triangle0 r2Square37).all fastCheckModel = true :=
  checked_append fastCheckModel ((Delta.modelsFor r2Triangle0 r2Square37)) 5 r2Checked_0_37_part0 (r2Checked_0_37_part1)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
set_option profiler true in
theorem r2Checked_0_38 : (Delta.modelsFor r2Triangle0 r2Square38).all fastCheckModel = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
set_option profiler true in
theorem r2Checked_0_39_part0 : (((Delta.modelsFor r2Triangle0 r2Square39)).take 5).all fastCheckModel = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
set_option profiler true in
theorem r2Checked_0_39_part1 : (((Delta.modelsFor r2Triangle0 r2Square39)).drop 5).all fastCheckModel = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem r2Checked_0_39 : (Delta.modelsFor r2Triangle0 r2Square39).all fastCheckModel = true :=
  checked_append fastCheckModel ((Delta.modelsFor r2Triangle0 r2Square39)) 5 r2Checked_0_39_part0 (r2Checked_0_39_part1)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
set_option profiler true in
theorem r2Checked_0_40_part0 : (((Delta.modelsFor r2Triangle0 r2Square40)).take 5).all fastCheckModel = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
set_option profiler true in
theorem r2Checked_0_40_part1 : ((((Delta.modelsFor r2Triangle0 r2Square40)).drop 5).take 5).all fastCheckModel = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
set_option profiler true in
theorem r2Checked_0_40_part2 : ((((Delta.modelsFor r2Triangle0 r2Square40)).drop 5).drop 5).all fastCheckModel = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem r2Checked_0_40 : (Delta.modelsFor r2Triangle0 r2Square40).all fastCheckModel = true :=
  checked_append fastCheckModel ((Delta.modelsFor r2Triangle0 r2Square40)) 5 r2Checked_0_40_part0 (checked_append fastCheckModel (((Delta.modelsFor r2Triangle0 r2Square40)).drop 5) 5 r2Checked_0_40_part1 (r2Checked_0_40_part2))

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
set_option profiler true in
theorem r2Checked_0_41 : (Delta.modelsFor r2Triangle0 r2Square41).all fastCheckModel = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
set_option profiler true in
theorem r2Checked_0_42 : (Delta.modelsFor r2Triangle0 r2Square42).all fastCheckModel = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
set_option profiler true in
theorem r2Checked_0_43 : (Delta.modelsFor r2Triangle0 r2Square43).all fastCheckModel = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
set_option profiler true in
theorem r2Checked_0_44 : (Delta.modelsFor r2Triangle0 r2Square44).all fastCheckModel = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
set_option profiler true in
theorem r2Checked_0_45_part0 : (((Delta.modelsFor r2Triangle0 r2Square45)).take 5).all fastCheckModel = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
set_option profiler true in
theorem r2Checked_0_45_part1 : (((Delta.modelsFor r2Triangle0 r2Square45)).drop 5).all fastCheckModel = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem r2Checked_0_45 : (Delta.modelsFor r2Triangle0 r2Square45).all fastCheckModel = true :=
  checked_append fastCheckModel ((Delta.modelsFor r2Triangle0 r2Square45)) 5 r2Checked_0_45_part0 (r2Checked_0_45_part1)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
set_option profiler true in
theorem r2Checked_0_46 : (Delta.modelsFor r2Triangle0 r2Square46).all fastCheckModel = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
set_option profiler true in
theorem r2Checked_0_47_part0 : (((Delta.modelsFor r2Triangle0 r2Square47)).take 5).all fastCheckModel = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
set_option profiler true in
theorem r2Checked_0_47_part1 : (((Delta.modelsFor r2Triangle0 r2Square47)).drop 5).all fastCheckModel = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem r2Checked_0_47 : (Delta.modelsFor r2Triangle0 r2Square47).all fastCheckModel = true :=
  checked_append fastCheckModel ((Delta.modelsFor r2Triangle0 r2Square47)) 5 r2Checked_0_47_part0 (r2Checked_0_47_part1)

def r2SChunk0_36 : List Delta.Profile := [r2Square36,r2Square37,r2Square38,r2Square39,r2Square40,r2Square41,r2Square42,r2Square43,r2Square44,r2Square45,r2Square46,r2Square47]
set_option maxHeartbeats 0 in
theorem r2T0S36_checked : (r2SChunk0_36.flatMap (Delta.modelsFor r2Triangle0)).all fastCheckModel = true := by
  simp only [List.all_flatMap,r2SChunk0_36,List.all_cons,List.all_nil,Bool.true_and,r2Checked_0_36,
    r2Checked_0_37,
    r2Checked_0_38,
    r2Checked_0_39,
    r2Checked_0_40,
    r2Checked_0_41,
    r2Checked_0_42,
    r2Checked_0_43,
    r2Checked_0_44,
    r2Checked_0_45,
    r2Checked_0_46,
    r2Checked_0_47]

end CurvedDudeney.Epsilon
