import audit.Square34.C0_2_9

namespace CurvedJ3.AuditSheets34
open CurvedJ3.AuditGap CurvedJ3.AuditPort
set_option maxRecDepth 65536
set_option maxHeartbeats 3000000
theorem c0_2Bp93 : readPod false (some c0_2K) 4 ([5,0,3,2],[1,0,0,1,0,1,1,0]) = [] := by decide +kernel
theorem c0_2Bp94 : readPod false (some c0_2K) 4 ([5,0,3,3],[1,0,1,0,0,1,1,0]) = [] := by decide +kernel

theorem c0_2Bp95 : readPod false (some c0_2K) 4 ([5,0,3,5],[1,0,1,1,0,0,1,0]) = [] := by decide +kernel
theorem c0_2Bp96 : readPod false (some c0_2K) 4 ([5,0,3,6],[1,0,1,1,0,1,0,0]) = [] := by decide +kernel

theorem c0_2Bp97 : readPod false (some c0_2K) 4 ([5,0,5,0],[0,0,1,2,0,0,1,0]) = [] := by decide +kernel
theorem c0_2Bp98 : readPod false (some c0_2K) 4 ([5,0,5,2],[1,0,0,2,0,0,1,0]) = [] := by decide +kernel
theorem c0_2Bp99 : readPod false (some c0_2K) 4 ([5,0,5,3],[1,0,1,1,0,0,1,0]) = [] := by decide +kernel

end CurvedJ3.AuditSheets34
