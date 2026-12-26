import audit.Square34.C0_2_7

namespace CurvedJ3.AuditSheets34
open CurvedJ3.AuditGap CurvedJ3.AuditPort
set_option maxRecDepth 65536
set_option maxHeartbeats 3000000
theorem c0_2Bp74 : readPod false (some c0_2K) 4 ([3,6,2,0],[1,0,0,1,0,2,0,0]) = [] := by decide +kernel
theorem c0_2Bp75 : readPod false (some c0_2K) 4 ([3,6,2,3],[2,0,0,0,0,2,0,0]) = [] := by decide +kernel
theorem c0_2Bp76 : readPod false (some c0_2K) 4 ([3,6,2,5],[2,0,0,1,0,1,0,0]) = [] := by decide +kernel
theorem c0_2Bp77 : readPod false (some c0_2K) 4 ([3,6,3,0],[1,0,1,0,0,2,0,0]) = [] := by decide +kernel
theorem c0_2Bp78 : readPod false (some c0_2K) 4 ([3,6,3,2],[2,0,0,0,0,2,0,0]) = [] := by decide +kernel

theorem c0_2Bp79 : readPod false (some c0_2K) 4 ([3,6,3,5],[2,0,1,0,0,1,0,0]) = [] := by decide +kernel
theorem c0_2Bp80 : readPod false (some c0_2K) 4 ([3,6,5,0],[1,0,1,1,0,1,0,0]) = [] := by decide +kernel
theorem c0_2Bp81 : readPod false (some c0_2K) 4 ([3,6,5,2],[2,0,0,1,0,1,0,0]) = [] := by decide +kernel

theorem c0_2Bp82 : readPod false (some c0_2K) 4 ([3,6,5,3],[2,0,1,0,0,1,0,0]) = [] := by decide +kernel
theorem c0_2Bp83 : readPod false (some c0_2K) 4 ([3,6,5,5],[2,0,1,1,0,0,0,0]) = [] := by decide +kernel
theorem c0_2Bp84 : readPod false (some c0_2K) 4 ([5,0,0,2],[0,0,0,2,0,1,1,0]) = [] := by decide +kernel

end CurvedJ3.AuditSheets34
