import audit.Square34.C0_2_5

namespace CurvedJ3.AuditSheets34
open CurvedJ3.AuditGap CurvedJ3.AuditPort
set_option maxRecDepth 65536
set_option maxHeartbeats 3000000
theorem c0_2Bp55 : readPod false (some c0_2K) 4 ([3,5,2,3],[2,0,0,0,0,1,1,0]) = [] := by decide +kernel
theorem c0_2Bp56 : readPod false (some c0_2K) 4 ([3,5,2,5],[2,0,0,1,0,0,1,0]) = [] := by decide +kernel
theorem c0_2Bp57 : readPod false (some c0_2K) 4 ([3,5,2,6],[2,0,0,1,0,1,0,0]) = [] := by decide +kernel

theorem c0_2Bp58 : readPod false (some c0_2K) 4 ([3,5,3,0],[1,0,1,0,0,1,1,0]) = [] := by decide +kernel
theorem c0_2Bp59 : readPod false (some c0_2K) 4 ([3,5,3,2],[2,0,0,0,0,1,1,0]) = [] := by decide +kernel
theorem c0_2Bp60 : readPod false (some c0_2K) 4 ([3,5,3,5],[2,0,1,0,0,0,1,0]) = [] := by decide +kernel

theorem c0_2Bp61 : readPod false (some c0_2K) 4 ([3,5,3,6],[2,0,1,0,0,1,0,0]) = [] := by decide +kernel
theorem c0_2Bp62 : readPod false (some c0_2K) 4 ([3,5,5,0],[1,0,1,1,0,0,1,0]) = [] := by decide +kernel
theorem c0_2Bp63 : readPod false (some c0_2K) 4 ([3,5,5,2],[2,0,0,1,0,0,1,0]) = [] := by decide +kernel

end CurvedJ3.AuditSheets34
