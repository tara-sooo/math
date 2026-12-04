import CurvedDudeney.Epsilon.RoundTwoCheckBase

set_option autoImplicit false
namespace CurvedDudeney.Epsilon

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
set_option profiler true in
theorem r2Checked_4_72 : (Delta.modelsFor r2Triangle4 r2Square72).all fastCheckModel = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
set_option profiler true in
theorem r2Checked_4_73_part0 : (((Delta.modelsFor r2Triangle4 r2Square73)).take 5).all fastCheckModel = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
set_option profiler true in
theorem r2Checked_4_73_part1 : (((Delta.modelsFor r2Triangle4 r2Square73)).drop 5).all fastCheckModel = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem r2Checked_4_73 : (Delta.modelsFor r2Triangle4 r2Square73).all fastCheckModel = true :=
  checked_append fastCheckModel ((Delta.modelsFor r2Triangle4 r2Square73)) 5 r2Checked_4_73_part0 (r2Checked_4_73_part1)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
set_option profiler true in
theorem r2Checked_4_74 : (Delta.modelsFor r2Triangle4 r2Square74).all fastCheckModel = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
set_option profiler true in
theorem r2Checked_4_75 : (Delta.modelsFor r2Triangle4 r2Square75).all fastCheckModel = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
set_option profiler true in
theorem r2Checked_4_76 : (Delta.modelsFor r2Triangle4 r2Square76).all fastCheckModel = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
set_option profiler true in
theorem r2Checked_4_77 : (Delta.modelsFor r2Triangle4 r2Square77).all fastCheckModel = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
set_option profiler true in
theorem r2Checked_4_78 : (Delta.modelsFor r2Triangle4 r2Square78).all fastCheckModel = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
set_option profiler true in
theorem r2Checked_4_79 : (Delta.modelsFor r2Triangle4 r2Square79).all fastCheckModel = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
set_option profiler true in
theorem r2Checked_4_80 : (Delta.modelsFor r2Triangle4 r2Square80).all fastCheckModel = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
set_option profiler true in
theorem r2Checked_4_81 : (Delta.modelsFor r2Triangle4 r2Square81).all fastCheckModel = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
set_option profiler true in
theorem r2Checked_4_82 : (Delta.modelsFor r2Triangle4 r2Square82).all fastCheckModel = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
set_option profiler true in
theorem r2Checked_4_83 : (Delta.modelsFor r2Triangle4 r2Square83).all fastCheckModel = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
set_option profiler true in
theorem r2Checked_4_84_part0 : (((Delta.modelsFor r2Triangle4 r2Square84)).take 5).all fastCheckModel = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
set_option profiler true in
theorem r2Checked_4_84_part1 : (((Delta.modelsFor r2Triangle4 r2Square84)).drop 5).all fastCheckModel = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem r2Checked_4_84 : (Delta.modelsFor r2Triangle4 r2Square84).all fastCheckModel = true :=
  checked_append fastCheckModel ((Delta.modelsFor r2Triangle4 r2Square84)) 5 r2Checked_4_84_part0 (r2Checked_4_84_part1)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
set_option profiler true in
theorem r2Checked_4_85 : (Delta.modelsFor r2Triangle4 r2Square85).all fastCheckModel = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
set_option profiler true in
theorem r2Checked_4_86 : (Delta.modelsFor r2Triangle4 r2Square86).all fastCheckModel = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
set_option profiler true in
theorem r2Checked_4_87 : (Delta.modelsFor r2Triangle4 r2Square87).all fastCheckModel = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
set_option profiler true in
theorem r2Checked_4_88 : (Delta.modelsFor r2Triangle4 r2Square88).all fastCheckModel = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
set_option profiler true in
theorem r2Checked_4_89 : (Delta.modelsFor r2Triangle4 r2Square89).all fastCheckModel = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
set_option profiler true in
theorem r2Checked_4_90 : (Delta.modelsFor r2Triangle4 r2Square90).all fastCheckModel = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
set_option profiler true in
theorem r2Checked_4_91 : (Delta.modelsFor r2Triangle4 r2Square91).all fastCheckModel = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
set_option profiler true in
theorem r2Checked_4_92 : (Delta.modelsFor r2Triangle4 r2Square92).all fastCheckModel = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
set_option profiler true in
theorem r2Checked_4_93 : (Delta.modelsFor r2Triangle4 r2Square93).all fastCheckModel = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
set_option profiler true in
theorem r2Checked_4_94 : (Delta.modelsFor r2Triangle4 r2Square94).all fastCheckModel = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
set_option profiler true in
theorem r2Checked_4_95 : (Delta.modelsFor r2Triangle4 r2Square95).all fastCheckModel = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
set_option profiler true in
theorem r2Checked_4_96 : (Delta.modelsFor r2Triangle4 r2Square96).all fastCheckModel = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
set_option profiler true in
theorem r2Checked_4_97 : (Delta.modelsFor r2Triangle4 r2Square97).all fastCheckModel = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
set_option profiler true in
theorem r2Checked_4_98 : (Delta.modelsFor r2Triangle4 r2Square98).all fastCheckModel = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
set_option profiler true in
theorem r2Checked_4_99 : (Delta.modelsFor r2Triangle4 r2Square99).all fastCheckModel = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
set_option profiler true in
theorem r2Checked_4_100 : (Delta.modelsFor r2Triangle4 r2Square100).all fastCheckModel = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
set_option profiler true in
theorem r2Checked_4_101 : (Delta.modelsFor r2Triangle4 r2Square101).all fastCheckModel = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
set_option profiler true in
theorem r2Checked_4_102 : (Delta.modelsFor r2Triangle4 r2Square102).all fastCheckModel = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
set_option profiler true in
theorem r2Checked_4_103 : (Delta.modelsFor r2Triangle4 r2Square103).all fastCheckModel = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
set_option profiler true in
theorem r2Checked_4_104 : (Delta.modelsFor r2Triangle4 r2Square104).all fastCheckModel = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
set_option profiler true in
theorem r2Checked_4_105 : (Delta.modelsFor r2Triangle4 r2Square105).all fastCheckModel = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
set_option profiler true in
theorem r2Checked_4_106 : (Delta.modelsFor r2Triangle4 r2Square106).all fastCheckModel = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
set_option profiler true in
theorem r2Checked_4_107 : (Delta.modelsFor r2Triangle4 r2Square107).all fastCheckModel = true := by decide +kernel

def r2SChunk4_72 : List Delta.Profile := [r2Square72,r2Square73,r2Square74,r2Square75,r2Square76,r2Square77,r2Square78,r2Square79,r2Square80,r2Square81,r2Square82,r2Square83,r2Square84,r2Square85,r2Square86,r2Square87,r2Square88,r2Square89,r2Square90,r2Square91,r2Square92,r2Square93,r2Square94,r2Square95,r2Square96,r2Square97,r2Square98,r2Square99,r2Square100,r2Square101,r2Square102,r2Square103,r2Square104,r2Square105,r2Square106,r2Square107]
set_option maxHeartbeats 0 in
theorem r2T4S72_checked : (r2SChunk4_72.flatMap (Delta.modelsFor r2Triangle4)).all fastCheckModel = true := by
  simp only [List.all_flatMap,r2SChunk4_72,List.all_cons,List.all_nil,Bool.true_and,r2Checked_4_72,
    r2Checked_4_73,
    r2Checked_4_74,
    r2Checked_4_75,
    r2Checked_4_76,
    r2Checked_4_77,
    r2Checked_4_78,
    r2Checked_4_79,
    r2Checked_4_80,
    r2Checked_4_81,
    r2Checked_4_82,
    r2Checked_4_83,
    r2Checked_4_84,
    r2Checked_4_85,
    r2Checked_4_86,
    r2Checked_4_87,
    r2Checked_4_88,
    r2Checked_4_89,
    r2Checked_4_90,
    r2Checked_4_91,
    r2Checked_4_92,
    r2Checked_4_93,
    r2Checked_4_94,
    r2Checked_4_95,
    r2Checked_4_96,
    r2Checked_4_97,
    r2Checked_4_98,
    r2Checked_4_99,
    r2Checked_4_100,
    r2Checked_4_101,
    r2Checked_4_102,
    r2Checked_4_103,
    r2Checked_4_104,
    r2Checked_4_105,
    r2Checked_4_106,
    r2Checked_4_107]

end CurvedDudeney.Epsilon
