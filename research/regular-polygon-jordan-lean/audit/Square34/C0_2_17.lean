import audit.Square34.C0_2_16

namespace CurvedJ3.AuditSheets34
open CurvedJ3.AuditGap CurvedJ3.AuditPort
set_option maxRecDepth 65536
set_option maxHeartbeats 3000000
theorem c0_2Bp157 : readPod false (some c0_2K) 4 ([5,6,0,5],[1,0,1,2,0,0,0,0]) = [] := by decide +kernel
theorem c0_2Bp158 : readPod false (some c0_2K) 4 ([5,6,2,0],[1,0,0,2,0,1,0,0]) = [] := by decide +kernel
theorem c0_2Bp159 : readPod false (some c0_2K) 4 ([5,6,2,3],[2,0,0,1,0,1,0,0]) = [] := by decide +kernel
theorem c0_2Bp160 : readPod false (some c0_2K) 4 ([5,6,2,5],[2,0,0,2,0,0,0,0]) = [] := by decide +kernel

theorem c0_2Bp161 : readPod false (some c0_2K) 4 ([5,6,3,0],[1,0,1,1,0,1,0,0]) = [] := by decide +kernel
theorem c0_2Bp162 : readPod false (some c0_2K) 4 ([5,6,3,2],[2,0,0,1,0,1,0,0]) = [] := by decide +kernel
theorem c0_2Bp163 : readPod false (some c0_2K) 4 ([5,6,3,3],[2,0,1,0,0,1,0,0]) = [] := by decide +kernel

theorem c0_2Bp164 : readPod false (some c0_2K) 4 ([5,6,3,5],[2,0,1,1,0,0,0,0]) = [] := by decide +kernel
theorem c0_2Bp165 : readPod false (some c0_2K) 4 ([5,6,5,0],[1,0,1,2,0,0,0,0]) = [] := by decide +kernel
theorem c0_2Bp166 : readPod false (some c0_2K) 4 ([5,6,5,2],[2,0,0,2,0,0,0,0]) = [] := by decide +kernel
theorem c0_2Bp167 : readPod false (some c0_2K) 4 ([5,6,5,3],[2,0,1,1,0,0,0,0]) = [] := by decide +kernel

end CurvedJ3.AuditSheets34
