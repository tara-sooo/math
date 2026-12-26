import audit.Square34.C0_4_7

namespace CurvedJ3.AuditSheets34
open CurvedJ3.AuditGap CurvedJ3.AuditPort
set_option maxRecDepth 65536
set_option maxHeartbeats 3000000
theorem c0_4Bp74 : readPod false (some c0_4K) 4 ([3,6,3,0],[1,0,0,0,1,2,0,0]) = [] := by decide +kernel
theorem c0_4Bp75 : readPod false (some c0_4K) 4 ([3,6,3,4],[2,0,0,0,0,2,0,0]) = [] := by decide +kernel
theorem c0_4Bp76 : readPod false (some c0_4K) 4 ([3,6,3,5],[2,0,0,0,1,1,0,0]) = [] := by decide +kernel
theorem c0_4Bp77 : readPod false (some c0_4K) 4 ([3,6,4,0],[1,0,0,1,0,2,0,0]) = [] := by decide +kernel
theorem c0_4Bp78 : readPod false (some c0_4K) 4 ([3,6,4,3],[2,0,0,0,0,2,0,0]) = [] := by decide +kernel

theorem c0_4Bp79 : readPod false (some c0_4K) 4 ([3,6,4,5],[2,0,0,1,0,1,0,0]) = [] := by decide +kernel
theorem c0_4Bp80 : readPod false (some c0_4K) 4 ([3,6,5,0],[1,0,0,1,1,1,0,0]) = [] := by decide +kernel
theorem c0_4Bp81 : readPod false (some c0_4K) 4 ([3,6,5,3],[2,0,0,0,1,1,0,0]) = [] := by decide +kernel

theorem c0_4Bp82 : readPod false (some c0_4K) 4 ([3,6,5,4],[2,0,0,1,0,1,0,0]) = [] := by decide +kernel
theorem c0_4Bp83 : readPod false (some c0_4K) 4 ([3,6,5,5],[2,0,0,1,1,0,0,0]) = [] := by decide +kernel
theorem c0_4Bp84 : readPod false (some c0_4K) 4 ([5,0,0,3],[0,0,0,1,1,1,1,0]) = [] := by decide +kernel

end CurvedJ3.AuditSheets34
