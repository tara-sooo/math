import CurvedDudeney.Epsilon.RoundTwoCheckBase

set_option autoImplicit false
namespace CurvedDudeney.Epsilon

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
set_option profiler true in
theorem r2Checked_0_24_part0 : (((Delta.modelsFor r2Triangle0 r2Square24)).take 5).all fastCheckModel = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
set_option profiler true in
theorem r2Checked_0_24_part1 : (((Delta.modelsFor r2Triangle0 r2Square24)).drop 5).all fastCheckModel = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem r2Checked_0_24 : (Delta.modelsFor r2Triangle0 r2Square24).all fastCheckModel = true :=
  checked_append fastCheckModel ((Delta.modelsFor r2Triangle0 r2Square24)) 5 r2Checked_0_24_part0 (r2Checked_0_24_part1)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
set_option profiler true in
theorem r2Checked_0_25 : (Delta.modelsFor r2Triangle0 r2Square25).all fastCheckModel = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
set_option profiler true in
theorem r2Checked_0_26_part0 : (((Delta.modelsFor r2Triangle0 r2Square26)).take 5).all fastCheckModel = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
set_option profiler true in
theorem r2Checked_0_26_part1 : ((((Delta.modelsFor r2Triangle0 r2Square26)).drop 5).take 5).all fastCheckModel = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
set_option profiler true in
theorem r2Checked_0_26_part2 : ((((Delta.modelsFor r2Triangle0 r2Square26)).drop 5).drop 5).all fastCheckModel = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem r2Checked_0_26 : (Delta.modelsFor r2Triangle0 r2Square26).all fastCheckModel = true :=
  checked_append fastCheckModel ((Delta.modelsFor r2Triangle0 r2Square26)) 5 r2Checked_0_26_part0 (checked_append fastCheckModel (((Delta.modelsFor r2Triangle0 r2Square26)).drop 5) 5 r2Checked_0_26_part1 (r2Checked_0_26_part2))

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
set_option profiler true in
theorem r2Checked_0_27_part0 : (((Delta.modelsFor r2Triangle0 r2Square27)).take 5).all fastCheckModel = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
set_option profiler true in
theorem r2Checked_0_27_part1 : (((Delta.modelsFor r2Triangle0 r2Square27)).drop 5).all fastCheckModel = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem r2Checked_0_27 : (Delta.modelsFor r2Triangle0 r2Square27).all fastCheckModel = true :=
  checked_append fastCheckModel ((Delta.modelsFor r2Triangle0 r2Square27)) 5 r2Checked_0_27_part0 (r2Checked_0_27_part1)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
set_option profiler true in
theorem r2Checked_0_28 : (Delta.modelsFor r2Triangle0 r2Square28).all fastCheckModel = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
set_option profiler true in
theorem r2Checked_0_29_part0 : (((Delta.modelsFor r2Triangle0 r2Square29)).take 5).all fastCheckModel = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
set_option profiler true in
theorem r2Checked_0_29_part1 : (((Delta.modelsFor r2Triangle0 r2Square29)).drop 5).all fastCheckModel = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem r2Checked_0_29 : (Delta.modelsFor r2Triangle0 r2Square29).all fastCheckModel = true :=
  checked_append fastCheckModel ((Delta.modelsFor r2Triangle0 r2Square29)) 5 r2Checked_0_29_part0 (r2Checked_0_29_part1)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
set_option profiler true in
theorem r2Checked_0_30 : (Delta.modelsFor r2Triangle0 r2Square30).all fastCheckModel = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
set_option profiler true in
theorem r2Checked_0_31_part0 : (((Delta.modelsFor r2Triangle0 r2Square31)).take 5).all fastCheckModel = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
set_option profiler true in
theorem r2Checked_0_31_part1 : (((Delta.modelsFor r2Triangle0 r2Square31)).drop 5).all fastCheckModel = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem r2Checked_0_31 : (Delta.modelsFor r2Triangle0 r2Square31).all fastCheckModel = true :=
  checked_append fastCheckModel ((Delta.modelsFor r2Triangle0 r2Square31)) 5 r2Checked_0_31_part0 (r2Checked_0_31_part1)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
set_option profiler true in
theorem r2Checked_0_32_part0 : (((Delta.modelsFor r2Triangle0 r2Square32)).take 5).all fastCheckModel = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
set_option profiler true in
theorem r2Checked_0_32_part1 : (((Delta.modelsFor r2Triangle0 r2Square32)).drop 5).all fastCheckModel = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem r2Checked_0_32 : (Delta.modelsFor r2Triangle0 r2Square32).all fastCheckModel = true :=
  checked_append fastCheckModel ((Delta.modelsFor r2Triangle0 r2Square32)) 5 r2Checked_0_32_part0 (r2Checked_0_32_part1)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
set_option profiler true in
theorem r2Checked_0_33_part0 : (((Delta.modelsFor r2Triangle0 r2Square33)).take 5).all fastCheckModel = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
set_option profiler true in
theorem r2Checked_0_33_part1 : (((Delta.modelsFor r2Triangle0 r2Square33)).drop 5).all fastCheckModel = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem r2Checked_0_33 : (Delta.modelsFor r2Triangle0 r2Square33).all fastCheckModel = true :=
  checked_append fastCheckModel ((Delta.modelsFor r2Triangle0 r2Square33)) 5 r2Checked_0_33_part0 (r2Checked_0_33_part1)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
set_option profiler true in
theorem r2Checked_0_34 : (Delta.modelsFor r2Triangle0 r2Square34).all fastCheckModel = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
set_option profiler true in
theorem r2Checked_0_35 : (Delta.modelsFor r2Triangle0 r2Square35).all fastCheckModel = true := by decide +kernel

def r2SChunk0_24 : List Delta.Profile := [r2Square24,r2Square25,r2Square26,r2Square27,r2Square28,r2Square29,r2Square30,r2Square31,r2Square32,r2Square33,r2Square34,r2Square35]
set_option maxHeartbeats 0 in
theorem r2T0S24_checked : (r2SChunk0_24.flatMap (Delta.modelsFor r2Triangle0)).all fastCheckModel = true := by
  simp only [List.all_flatMap,r2SChunk0_24,List.all_cons,List.all_nil,Bool.true_and,r2Checked_0_24,
    r2Checked_0_25,
    r2Checked_0_26,
    r2Checked_0_27,
    r2Checked_0_28,
    r2Checked_0_29,
    r2Checked_0_30,
    r2Checked_0_31,
    r2Checked_0_32,
    r2Checked_0_33,
    r2Checked_0_34,
    r2Checked_0_35]

end CurvedDudeney.Epsilon
