import audit.Square34.C0_4_11

namespace CurvedJ3.AuditSheets34
open CurvedJ3.AuditGap CurvedJ3.AuditPort
set_option maxRecDepth 65536
set_option maxHeartbeats 3000000
theorem c0_4Bp108 : readPod false (some c0_4K) 4 ([5,3,0,5],[1,0,0,1,1,0,1,0]) = [] := by decide +kernel
theorem c0_4Bp109 : readPod false (some c0_4K) 4 ([5,3,0,6],[1,0,0,1,1,1,0,0]) = [] := by decide +kernel

theorem c0_4Bp110 : readPod false (some c0_4K) 4 ([5,3,3,0],[1,0,0,0,1,1,1,0]) = [] := by decide +kernel
theorem c0_4Bp111 : readPod false (some c0_4K) 4 ([5,3,3,4],[2,0,0,0,0,1,1,0]) = [] := by decide +kernel
theorem c0_4Bp112 : readPod false (some c0_4K) 4 ([5,3,3,5],[2,0,0,0,1,0,1,0]) = [] := by decide +kernel

theorem c0_4Bp113 : readPod false (some c0_4K) 4 ([5,3,3,6],[2,0,0,0,1,1,0,0]) = [] := by decide +kernel
theorem c0_4Bp114 : readPod false (some c0_4K) 4 ([5,3,4,0],[1,0,0,1,0,1,1,0]) = [] := by decide +kernel
theorem c0_4Bp115 : readPod false (some c0_4K) 4 ([5,3,4,3],[2,0,0,0,0,1,1,0]) = [] := by decide +kernel

end CurvedJ3.AuditSheets34
