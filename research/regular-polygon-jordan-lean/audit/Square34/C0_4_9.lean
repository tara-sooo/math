import audit.Square34.C0_4_8

namespace CurvedJ3.AuditSheets34
open CurvedJ3.AuditGap CurvedJ3.AuditPort
set_option maxRecDepth 65536
set_option maxHeartbeats 3000000
theorem c0_4Bp85 : readPod false (some c0_4K) 4 ([5,0,0,4],[0,0,0,2,0,1,1,0]) = [] := by decide +kernel
theorem c0_4Bp86 : readPod false (some c0_4K) 4 ([5,0,0,5],[0,0,0,2,1,0,1,0]) = [] := by decide +kernel
theorem c0_4Bp87 : readPod false (some c0_4K) 4 ([5,0,0,6],[0,0,0,2,1,1,0,0]) = [] := by decide +kernel

theorem c0_4Bp88 : readPod false (some c0_4K) 4 ([5,0,3,0],[0,0,0,1,1,1,1,0]) = [] := by decide +kernel
theorem c0_4Bp89 : readPod false (some c0_4K) 4 ([5,0,3,3],[1,0,0,0,1,1,1,0]) = [] := by decide +kernel

theorem c0_4Bp90 : readPod false (some c0_4K) 4 ([5,0,3,4],[1,0,0,1,0,1,1,0]) = [] := by decide +kernel
theorem c0_4Bp91 : readPod false (some c0_4K) 4 ([5,0,3,5],[1,0,0,1,1,0,1,0]) = [] := by decide +kernel

end CurvedJ3.AuditSheets34
