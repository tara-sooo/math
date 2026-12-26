import audit.Square34.C0_2_10

namespace CurvedJ3.AuditSheets34
open CurvedJ3.AuditGap CurvedJ3.AuditPort
set_option maxRecDepth 65536
set_option maxHeartbeats 3000000
theorem c0_2Bp100 : readPod false (some c0_2K) 4 ([5,0,5,6],[1,0,1,2,0,0,0,0]) = [] := by decide +kernel
theorem c0_2Bp101 : readPod false (some c0_2K) 4 ([5,0,6,0],[0,0,1,2,0,1,0,0]) = [] := by decide +kernel
theorem c0_2Bp102 : readPod false (some c0_2K) 4 ([5,0,6,2],[1,0,0,2,0,1,0,0]) = [] := by decide +kernel

theorem c0_2Bp103 : readPod false (some c0_2K) 4 ([5,0,6,3],[1,0,1,1,0,1,0,0]) = [] := by decide +kernel
theorem c0_2Bp104 : readPod false (some c0_2K) 4 ([5,0,6,5],[1,0,1,2,0,0,0,0]) = [] := by decide +kernel
theorem c0_2Bp105 : readPod false (some c0_2K) 4 ([5,2,0,0],[0,0,0,2,0,1,1,0]) = [] := by decide +kernel

theorem c0_2Bp106 : readPod false (some c0_2K) 4 ([5,2,0,3],[1,0,0,1,0,1,1,0]) = [] := by decide +kernel
theorem c0_2Bp107 : readPod false (some c0_2K) 4 ([5,2,0,5],[1,0,0,2,0,0,1,0]) = [] := by decide +kernel
theorem c0_2Bp108 : readPod false (some c0_2K) 4 ([5,2,0,6],[1,0,0,2,0,1,0,0]) = [] := by decide +kernel

end CurvedJ3.AuditSheets34
