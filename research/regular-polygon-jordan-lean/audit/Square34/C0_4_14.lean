import audit.Square34.C0_4_13

namespace CurvedJ3.AuditSheets34
open CurvedJ3.AuditGap CurvedJ3.AuditPort
set_option maxRecDepth 65536
set_option maxHeartbeats 3000000
theorem c0_4Bp125 : readPod false (some c0_4K) 4 ([5,3,6,5],[2,0,0,1,1,0,0,0]) = [] := by decide +kernel
theorem c0_4Bp126 : readPod false (some c0_4K) 4 ([5,4,0,0],[0,0,0,2,0,1,1,0]) = [] := by decide +kernel
theorem c0_4Bp127 : readPod false (some c0_4K) 4 ([5,4,0,3],[1,0,0,1,0,1,1,0]) = [] := by decide +kernel

theorem c0_4Bp128 : readPod false (some c0_4K) 4 ([5,4,0,5],[1,0,0,2,0,0,1,0]) = [] := by decide +kernel
theorem c0_4Bp129 : readPod false (some c0_4K) 4 ([5,4,0,6],[1,0,0,2,0,1,0,0]) = [] := by decide +kernel
theorem c0_4Bp130 : readPod false (some c0_4K) 4 ([5,4,3,0],[1,0,0,1,0,1,1,0]) = [] := by decide +kernel

theorem c0_4Bp131 : readPod false (some c0_4K) 4 ([5,4,3,3],[2,0,0,0,0,1,1,0]) = [] := by decide +kernel
theorem c0_4Bp132 : readPod false (some c0_4K) 4 ([5,4,3,5],[2,0,0,1,0,0,1,0]) = [] := by decide +kernel
theorem c0_4Bp133 : readPod false (some c0_4K) 4 ([5,4,3,6],[2,0,0,1,0,1,0,0]) = [] := by decide +kernel
theorem c0_4Bp134 : readPod false (some c0_4K) 4 ([5,4,5,0],[1,0,0,2,0,0,1,0]) = [] := by decide +kernel

end CurvedJ3.AuditSheets34
