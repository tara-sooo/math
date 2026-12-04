import CurvedDudeney.Epsilon.RoundTwoCheckBase

set_option autoImplicit false
namespace CurvedDudeney.Epsilon

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
set_option profiler true in
theorem r2Checked_6_72 : (Delta.modelsFor r2Triangle6 r2Square72).all fastCheckModel = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
set_option profiler true in
theorem r2Checked_6_73_part0 : (((Delta.modelsFor r2Triangle6 r2Square73)).take 5).all fastCheckModel = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
set_option profiler true in
theorem r2Checked_6_73_part1 : (((Delta.modelsFor r2Triangle6 r2Square73)).drop 5).all fastCheckModel = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem r2Checked_6_73 : (Delta.modelsFor r2Triangle6 r2Square73).all fastCheckModel = true :=
  checked_append fastCheckModel ((Delta.modelsFor r2Triangle6 r2Square73)) 5 r2Checked_6_73_part0 (r2Checked_6_73_part1)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
set_option profiler true in
theorem r2Checked_6_74 : (Delta.modelsFor r2Triangle6 r2Square74).all fastCheckModel = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
set_option profiler true in
theorem r2Checked_6_75 : (Delta.modelsFor r2Triangle6 r2Square75).all fastCheckModel = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
set_option profiler true in
theorem r2Checked_6_76 : (Delta.modelsFor r2Triangle6 r2Square76).all fastCheckModel = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
set_option profiler true in
theorem r2Checked_6_77 : (Delta.modelsFor r2Triangle6 r2Square77).all fastCheckModel = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
set_option profiler true in
theorem r2Checked_6_78 : (Delta.modelsFor r2Triangle6 r2Square78).all fastCheckModel = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
set_option profiler true in
theorem r2Checked_6_79 : (Delta.modelsFor r2Triangle6 r2Square79).all fastCheckModel = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
set_option profiler true in
theorem r2Checked_6_80 : (Delta.modelsFor r2Triangle6 r2Square80).all fastCheckModel = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
set_option profiler true in
theorem r2Checked_6_81 : (Delta.modelsFor r2Triangle6 r2Square81).all fastCheckModel = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
set_option profiler true in
theorem r2Checked_6_82 : (Delta.modelsFor r2Triangle6 r2Square82).all fastCheckModel = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
set_option profiler true in
theorem r2Checked_6_83 : (Delta.modelsFor r2Triangle6 r2Square83).all fastCheckModel = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
set_option profiler true in
theorem r2Checked_6_84_part0 : (((Delta.modelsFor r2Triangle6 r2Square84)).take 5).all fastCheckModel = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
set_option profiler true in
theorem r2Checked_6_84_part1 : (((Delta.modelsFor r2Triangle6 r2Square84)).drop 5).all fastCheckModel = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem r2Checked_6_84 : (Delta.modelsFor r2Triangle6 r2Square84).all fastCheckModel = true :=
  checked_append fastCheckModel ((Delta.modelsFor r2Triangle6 r2Square84)) 5 r2Checked_6_84_part0 (r2Checked_6_84_part1)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
set_option profiler true in
theorem r2Checked_6_85 : (Delta.modelsFor r2Triangle6 r2Square85).all fastCheckModel = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
set_option profiler true in
theorem r2Checked_6_86 : (Delta.modelsFor r2Triangle6 r2Square86).all fastCheckModel = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
set_option profiler true in
theorem r2Checked_6_87 : (Delta.modelsFor r2Triangle6 r2Square87).all fastCheckModel = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
set_option profiler true in
theorem r2Checked_6_88 : (Delta.modelsFor r2Triangle6 r2Square88).all fastCheckModel = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
set_option profiler true in
theorem r2Checked_6_89 : (Delta.modelsFor r2Triangle6 r2Square89).all fastCheckModel = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
set_option profiler true in
theorem r2Checked_6_90 : (Delta.modelsFor r2Triangle6 r2Square90).all fastCheckModel = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
set_option profiler true in
theorem r2Checked_6_91 : (Delta.modelsFor r2Triangle6 r2Square91).all fastCheckModel = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
set_option profiler true in
theorem r2Checked_6_92 : (Delta.modelsFor r2Triangle6 r2Square92).all fastCheckModel = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
set_option profiler true in
theorem r2Checked_6_93 : (Delta.modelsFor r2Triangle6 r2Square93).all fastCheckModel = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
set_option profiler true in
theorem r2Checked_6_94 : (Delta.modelsFor r2Triangle6 r2Square94).all fastCheckModel = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
set_option profiler true in
theorem r2Checked_6_95 : (Delta.modelsFor r2Triangle6 r2Square95).all fastCheckModel = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
set_option profiler true in
theorem r2Checked_6_96 : (Delta.modelsFor r2Triangle6 r2Square96).all fastCheckModel = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
set_option profiler true in
theorem r2Checked_6_97 : (Delta.modelsFor r2Triangle6 r2Square97).all fastCheckModel = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
set_option profiler true in
theorem r2Checked_6_98 : (Delta.modelsFor r2Triangle6 r2Square98).all fastCheckModel = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
set_option profiler true in
theorem r2Checked_6_99 : (Delta.modelsFor r2Triangle6 r2Square99).all fastCheckModel = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
set_option profiler true in
theorem r2Checked_6_100 : (Delta.modelsFor r2Triangle6 r2Square100).all fastCheckModel = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
set_option profiler true in
theorem r2Checked_6_101 : (Delta.modelsFor r2Triangle6 r2Square101).all fastCheckModel = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
set_option profiler true in
theorem r2Checked_6_102 : (Delta.modelsFor r2Triangle6 r2Square102).all fastCheckModel = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
set_option profiler true in
theorem r2Checked_6_103 : (Delta.modelsFor r2Triangle6 r2Square103).all fastCheckModel = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
set_option profiler true in
theorem r2Checked_6_104 : (Delta.modelsFor r2Triangle6 r2Square104).all fastCheckModel = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
set_option profiler true in
theorem r2Checked_6_105 : (Delta.modelsFor r2Triangle6 r2Square105).all fastCheckModel = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
set_option profiler true in
theorem r2Checked_6_106 : (Delta.modelsFor r2Triangle6 r2Square106).all fastCheckModel = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
set_option profiler true in
theorem r2Checked_6_107 : (Delta.modelsFor r2Triangle6 r2Square107).all fastCheckModel = true := by decide +kernel

def r2SChunk6_72 : List Delta.Profile := [r2Square72,r2Square73,r2Square74,r2Square75,r2Square76,r2Square77,r2Square78,r2Square79,r2Square80,r2Square81,r2Square82,r2Square83,r2Square84,r2Square85,r2Square86,r2Square87,r2Square88,r2Square89,r2Square90,r2Square91,r2Square92,r2Square93,r2Square94,r2Square95,r2Square96,r2Square97,r2Square98,r2Square99,r2Square100,r2Square101,r2Square102,r2Square103,r2Square104,r2Square105,r2Square106,r2Square107]
set_option maxHeartbeats 0 in
theorem r2T6S72_checked : (r2SChunk6_72.flatMap (Delta.modelsFor r2Triangle6)).all fastCheckModel = true := by
  simp only [List.all_flatMap,r2SChunk6_72,List.all_cons,List.all_nil,Bool.true_and,r2Checked_6_72,
    r2Checked_6_73,
    r2Checked_6_74,
    r2Checked_6_75,
    r2Checked_6_76,
    r2Checked_6_77,
    r2Checked_6_78,
    r2Checked_6_79,
    r2Checked_6_80,
    r2Checked_6_81,
    r2Checked_6_82,
    r2Checked_6_83,
    r2Checked_6_84,
    r2Checked_6_85,
    r2Checked_6_86,
    r2Checked_6_87,
    r2Checked_6_88,
    r2Checked_6_89,
    r2Checked_6_90,
    r2Checked_6_91,
    r2Checked_6_92,
    r2Checked_6_93,
    r2Checked_6_94,
    r2Checked_6_95,
    r2Checked_6_96,
    r2Checked_6_97,
    r2Checked_6_98,
    r2Checked_6_99,
    r2Checked_6_100,
    r2Checked_6_101,
    r2Checked_6_102,
    r2Checked_6_103,
    r2Checked_6_104,
    r2Checked_6_105,
    r2Checked_6_106,
    r2Checked_6_107]

end CurvedDudeney.Epsilon
