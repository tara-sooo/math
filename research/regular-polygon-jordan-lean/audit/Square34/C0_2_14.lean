import audit.Square34.C0_2_13

namespace CurvedJ3.AuditSheets34
open CurvedJ3.AuditGap CurvedJ3.AuditPort
set_option maxRecDepth 65536
set_option maxHeartbeats 3000000
theorem c0_2Bp127 : readPod false (some c0_2K) 4 ([5,3,2,6],[2,0,0,1,0,1,0,0]) = [] := by decide +kernel
theorem c0_2Bp128 : readPod false (some c0_2K) 4 ([5,3,3,0],[1,0,1,0,0,1,1,0]) = [] := by decide +kernel
theorem c0_2Bp129 : readPod false (some c0_2K) 4 ([5,3,3,2],[2,0,0,0,0,1,1,0]) = [] := by decide +kernel

theorem c0_2Bp130 : readPod false (some c0_2K) 4 ([5,3,3,5],[2,0,1,0,0,0,1,0]) = [] := by decide +kernel
theorem c0_2Bp131 : readPod false (some c0_2K) 4 ([5,3,3,6],[2,0,1,0,0,1,0,0]) = [] := by decide +kernel
theorem c0_2Bp132 : readPod false (some c0_2K) 4 ([5,3,5,0],[1,0,1,1,0,0,1,0]) = [] := by decide +kernel

theorem c0_2Bp133 : readPod false (some c0_2K) 4 ([5,3,5,2],[2,0,0,1,0,0,1,0]) = [] := by decide +kernel
theorem c0_2Bp134 : readPod false (some c0_2K) 4 ([5,3,5,3],[2,0,1,0,0,0,1,0]) = [] := by decide +kernel
theorem c0_2Bp135 : readPod false (some c0_2K) 4 ([5,3,5,6],[2,0,1,1,0,0,0,0]) = [] := by decide +kernel

end CurvedJ3.AuditSheets34
