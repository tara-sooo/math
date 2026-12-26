import audit.Square34.C0_2_14

namespace CurvedJ3.AuditSheets34
open CurvedJ3.AuditGap CurvedJ3.AuditPort
set_option maxRecDepth 65536
set_option maxHeartbeats 3000000
theorem c0_2Bp136 : readPod false (some c0_2K) 4 ([5,3,6,0],[1,0,1,1,0,1,0,0]) = [] := by decide +kernel
theorem c0_2Bp137 : readPod false (some c0_2K) 4 ([5,3,6,2],[2,0,0,1,0,1,0,0]) = [] := by decide +kernel
theorem c0_2Bp138 : readPod false (some c0_2K) 4 ([5,3,6,3],[2,0,1,0,0,1,0,0]) = [] := by decide +kernel

theorem c0_2Bp139 : readPod false (some c0_2K) 4 ([5,3,6,5],[2,0,1,1,0,0,0,0]) = [] := by decide +kernel
theorem c0_2Bp140 : readPod false (some c0_2K) 4 ([5,5,0,0],[0,0,1,2,0,0,1,0]) = [] := by decide +kernel
theorem c0_2Bp141 : readPod false (some c0_2K) 4 ([5,5,0,2],[1,0,0,2,0,0,1,0]) = [] := by decide +kernel

theorem c0_2Bp142 : readPod false (some c0_2K) 4 ([5,5,0,3],[1,0,1,1,0,0,1,0]) = [] := by decide +kernel
theorem c0_2Bp143 : readPod false (some c0_2K) 4 ([5,5,0,6],[1,0,1,2,0,0,0,0]) = [] := by decide +kernel
theorem c0_2Bp144 : readPod false (some c0_2K) 4 ([5,5,2,0],[1,0,0,2,0,0,1,0]) = [] := by decide +kernel

end CurvedJ3.AuditSheets34
