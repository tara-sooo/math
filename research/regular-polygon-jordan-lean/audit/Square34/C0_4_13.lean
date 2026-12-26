import audit.Square34.C0_4_12

namespace CurvedJ3.AuditSheets34
open CurvedJ3.AuditGap CurvedJ3.AuditPort
set_option maxRecDepth 65536
set_option maxHeartbeats 3000000
theorem c0_4Bp116 : readPod false (some c0_4K) 4 ([5,3,4,5],[2,0,0,1,0,0,1,0]) = [] := by decide +kernel
theorem c0_4Bp117 : readPod false (some c0_4K) 4 ([5,3,4,6],[2,0,0,1,0,1,0,0]) = [] := by decide +kernel
theorem c0_4Bp118 : readPod false (some c0_4K) 4 ([5,3,5,0],[1,0,0,1,1,0,1,0]) = [] := by decide +kernel

theorem c0_4Bp119 : readPod false (some c0_4K) 4 ([5,3,5,3],[2,0,0,0,1,0,1,0]) = [] := by decide +kernel
theorem c0_4Bp120 : readPod false (some c0_4K) 4 ([5,3,5,4],[2,0,0,1,0,0,1,0]) = [] := by decide +kernel
theorem c0_4Bp121 : readPod false (some c0_4K) 4 ([5,3,5,6],[2,0,0,1,1,0,0,0]) = [] := by decide +kernel

theorem c0_4Bp122 : readPod false (some c0_4K) 4 ([5,3,6,0],[1,0,0,1,1,1,0,0]) = [] := by decide +kernel
theorem c0_4Bp123 : readPod false (some c0_4K) 4 ([5,3,6,3],[2,0,0,0,1,1,0,0]) = [] := by decide +kernel
theorem c0_4Bp124 : readPod false (some c0_4K) 4 ([5,3,6,4],[2,0,0,1,0,1,0,0]) = [] := by decide +kernel

end CurvedJ3.AuditSheets34
