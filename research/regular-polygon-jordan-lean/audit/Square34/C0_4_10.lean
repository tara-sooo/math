import audit.Square34.C0_4_9

namespace CurvedJ3.AuditSheets34
open CurvedJ3.AuditGap CurvedJ3.AuditPort
set_option maxRecDepth 65536
set_option maxHeartbeats 3000000
theorem c0_4Bp92 : readPod false (some c0_4K) 4 ([5,0,3,6],[1,0,0,1,1,1,0,0]) = [] := by decide +kernel
theorem c0_4Bp93 : readPod false (some c0_4K) 4 ([5,0,4,0],[0,0,0,2,0,1,1,0]) = [] := by decide +kernel

theorem c0_4Bp94 : readPod false (some c0_4K) 4 ([5,0,4,3],[1,0,0,1,0,1,1,0]) = [] := by decide +kernel
theorem c0_4Bp95 : readPod false (some c0_4K) 4 ([5,0,4,5],[1,0,0,2,0,0,1,0]) = [] := by decide +kernel
theorem c0_4Bp96 : readPod false (some c0_4K) 4 ([5,0,4,6],[1,0,0,2,0,1,0,0]) = [] := by decide +kernel

theorem c0_4Bp97 : readPod false (some c0_4K) 4 ([5,0,5,0],[0,0,0,2,1,0,1,0]) = [] := by decide +kernel
theorem c0_4Bp98 : readPod false (some c0_4K) 4 ([5,0,5,3],[1,0,0,1,1,0,1,0]) = [] := by decide +kernel
theorem c0_4Bp99 : readPod false (some c0_4K) 4 ([5,0,5,4],[1,0,0,2,0,0,1,0]) = [] := by decide +kernel

end CurvedJ3.AuditSheets34
