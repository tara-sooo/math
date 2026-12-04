import CurvedDudeney.Epsilon.RoundTwoCheckBase

set_option autoImplicit false
namespace CurvedDudeney.Epsilon

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
set_option profiler true in
theorem r2Checked_0_60_part0 : (((Delta.modelsFor r2Triangle0 r2Square60)).take 5).all fastCheckModel = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
set_option profiler true in
theorem r2Checked_0_60_part1 : (((Delta.modelsFor r2Triangle0 r2Square60)).drop 5).all fastCheckModel = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem r2Checked_0_60 : (Delta.modelsFor r2Triangle0 r2Square60).all fastCheckModel = true :=
  checked_append fastCheckModel ((Delta.modelsFor r2Triangle0 r2Square60)) 5 r2Checked_0_60_part0 (r2Checked_0_60_part1)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
set_option profiler true in
theorem r2Checked_0_61_part0 : (((Delta.modelsFor r2Triangle0 r2Square61)).take 5).all fastCheckModel = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
set_option profiler true in
theorem r2Checked_0_61_part1 : (((Delta.modelsFor r2Triangle0 r2Square61)).drop 5).all fastCheckModel = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem r2Checked_0_61 : (Delta.modelsFor r2Triangle0 r2Square61).all fastCheckModel = true :=
  checked_append fastCheckModel ((Delta.modelsFor r2Triangle0 r2Square61)) 5 r2Checked_0_61_part0 (r2Checked_0_61_part1)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
set_option profiler true in
theorem r2Checked_0_62 : (Delta.modelsFor r2Triangle0 r2Square62).all fastCheckModel = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
set_option profiler true in
theorem r2Checked_0_63 : (Delta.modelsFor r2Triangle0 r2Square63).all fastCheckModel = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
set_option profiler true in
theorem r2Checked_0_64 : (Delta.modelsFor r2Triangle0 r2Square64).all fastCheckModel = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
set_option profiler true in
theorem r2Checked_0_65_part0 : (((Delta.modelsFor r2Triangle0 r2Square65)).take 5).all fastCheckModel = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
set_option profiler true in
theorem r2Checked_0_65_part1 : (((Delta.modelsFor r2Triangle0 r2Square65)).drop 5).all fastCheckModel = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem r2Checked_0_65 : (Delta.modelsFor r2Triangle0 r2Square65).all fastCheckModel = true :=
  checked_append fastCheckModel ((Delta.modelsFor r2Triangle0 r2Square65)) 5 r2Checked_0_65_part0 (r2Checked_0_65_part1)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
set_option profiler true in
theorem r2Checked_0_66_part0 : (((Delta.modelsFor r2Triangle0 r2Square66)).take 5).all fastCheckModel = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
set_option profiler true in
theorem r2Checked_0_66_part1 : ((((Delta.modelsFor r2Triangle0 r2Square66)).drop 5).take 5).all fastCheckModel = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
set_option profiler true in
theorem r2Checked_0_66_part2 : ((((Delta.modelsFor r2Triangle0 r2Square66)).drop 5).drop 5).all fastCheckModel = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem r2Checked_0_66 : (Delta.modelsFor r2Triangle0 r2Square66).all fastCheckModel = true :=
  checked_append fastCheckModel ((Delta.modelsFor r2Triangle0 r2Square66)) 5 r2Checked_0_66_part0 (checked_append fastCheckModel (((Delta.modelsFor r2Triangle0 r2Square66)).drop 5) 5 r2Checked_0_66_part1 (r2Checked_0_66_part2))

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
set_option profiler true in
theorem r2Checked_0_67 : (Delta.modelsFor r2Triangle0 r2Square67).all fastCheckModel = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
set_option profiler true in
theorem r2Checked_0_68 : (Delta.modelsFor r2Triangle0 r2Square68).all fastCheckModel = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
set_option profiler true in
theorem r2Checked_0_69_part0 : (((Delta.modelsFor r2Triangle0 r2Square69)).take 5).all fastCheckModel = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
set_option profiler true in
theorem r2Checked_0_69_part1 : (((Delta.modelsFor r2Triangle0 r2Square69)).drop 5).all fastCheckModel = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem r2Checked_0_69 : (Delta.modelsFor r2Triangle0 r2Square69).all fastCheckModel = true :=
  checked_append fastCheckModel ((Delta.modelsFor r2Triangle0 r2Square69)) 5 r2Checked_0_69_part0 (r2Checked_0_69_part1)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
set_option profiler true in
theorem r2Checked_0_70_part0 : (((Delta.modelsFor r2Triangle0 r2Square70)).take 5).all fastCheckModel = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
set_option profiler true in
theorem r2Checked_0_70_part1 : ((((Delta.modelsFor r2Triangle0 r2Square70)).drop 5).take 5).all fastCheckModel = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
set_option profiler true in
theorem r2Checked_0_70_part2 : ((((Delta.modelsFor r2Triangle0 r2Square70)).drop 5).drop 5).all fastCheckModel = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem r2Checked_0_70 : (Delta.modelsFor r2Triangle0 r2Square70).all fastCheckModel = true :=
  checked_append fastCheckModel ((Delta.modelsFor r2Triangle0 r2Square70)) 5 r2Checked_0_70_part0 (checked_append fastCheckModel (((Delta.modelsFor r2Triangle0 r2Square70)).drop 5) 5 r2Checked_0_70_part1 (r2Checked_0_70_part2))

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
set_option profiler true in
theorem r2Checked_0_71_part0 : (((Delta.modelsFor r2Triangle0 r2Square71)).take 5).all fastCheckModel = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
set_option profiler true in
theorem r2Checked_0_71_part1 : (((Delta.modelsFor r2Triangle0 r2Square71)).drop 5).all fastCheckModel = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem r2Checked_0_71 : (Delta.modelsFor r2Triangle0 r2Square71).all fastCheckModel = true :=
  checked_append fastCheckModel ((Delta.modelsFor r2Triangle0 r2Square71)) 5 r2Checked_0_71_part0 (r2Checked_0_71_part1)

def r2SChunk0_60 : List Delta.Profile := [r2Square60,r2Square61,r2Square62,r2Square63,r2Square64,r2Square65,r2Square66,r2Square67,r2Square68,r2Square69,r2Square70,r2Square71]
set_option maxHeartbeats 0 in
theorem r2T0S60_checked : (r2SChunk0_60.flatMap (Delta.modelsFor r2Triangle0)).all fastCheckModel = true := by
  simp only [List.all_flatMap,r2SChunk0_60,List.all_cons,List.all_nil,Bool.true_and,r2Checked_0_60,
    r2Checked_0_61,
    r2Checked_0_62,
    r2Checked_0_63,
    r2Checked_0_64,
    r2Checked_0_65,
    r2Checked_0_66,
    r2Checked_0_67,
    r2Checked_0_68,
    r2Checked_0_69,
    r2Checked_0_70,
    r2Checked_0_71]

end CurvedDudeney.Epsilon
