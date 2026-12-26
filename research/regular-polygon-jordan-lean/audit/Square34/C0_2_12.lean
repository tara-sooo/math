import audit.Square34.C0_2_11

namespace CurvedJ3.AuditSheets34
open CurvedJ3.AuditGap CurvedJ3.AuditPort
set_option maxRecDepth 65536
set_option maxHeartbeats 3000000
theorem c0_2Bp109 : readPod false (some c0_2K) 4 ([5,2,3,0],[1,0,0,1,0,1,1,0]) = [] := by decide +kernel
theorem c0_2Bp110 : readPod false (some c0_2K) 4 ([5,2,3,3],[2,0,0,0,0,1,1,0]) = [] := by decide +kernel
theorem c0_2Bp111 : readPod false (some c0_2K) 4 ([5,2,3,5],[2,0,0,1,0,0,1,0]) = [] := by decide +kernel

theorem c0_2Bp112 : readPod false (some c0_2K) 4 ([5,2,3,6],[2,0,0,1,0,1,0,0]) = [] := by decide +kernel
theorem c0_2Bp113 : readPod false (some c0_2K) 4 ([5,2,5,0],[1,0,0,2,0,0,1,0]) = [] := by decide +kernel
theorem c0_2Bp114 : readPod false (some c0_2K) 4 ([5,2,5,3],[2,0,0,1,0,0,1,0]) = [] := by decide +kernel
theorem c0_2Bp115 : readPod false (some c0_2K) 4 ([5,2,5,6],[2,0,0,2,0,0,0,0]) = [] := by decide +kernel
theorem c0_2Bp116 : readPod false (some c0_2K) 4 ([5,2,6,0],[1,0,0,2,0,1,0,0]) = [] := by decide +kernel

theorem c0_2Bp117 : readPod false (some c0_2K) 4 ([5,2,6,3],[2,0,0,1,0,1,0,0]) = [] := by decide +kernel
theorem c0_2Bp118 : readPod false (some c0_2K) 4 ([5,2,6,5],[2,0,0,2,0,0,0,0]) = [] := by decide +kernel
theorem c0_2Bp119 : readPod false (some c0_2K) 4 ([5,3,0,0],[0,0,1,1,0,1,1,0]) = [] := by decide +kernel

end CurvedJ3.AuditSheets34
