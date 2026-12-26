import audit.Square34.C0_4_5

namespace CurvedJ3.AuditSheets34
open CurvedJ3.AuditGap CurvedJ3.AuditPort
set_option maxRecDepth 65536
set_option maxHeartbeats 3000000
theorem c0_4Bp55 : readPod false (some c0_4K) 4 ([3,5,3,4],[2,0,0,0,0,1,1,0]) = [] := by decide +kernel
theorem c0_4Bp56 : readPod false (some c0_4K) 4 ([3,5,3,5],[2,0,0,0,1,0,1,0]) = [] := by decide +kernel
theorem c0_4Bp57 : readPod false (some c0_4K) 4 ([3,5,3,6],[2,0,0,0,1,1,0,0]) = [] := by decide +kernel

theorem c0_4Bp58 : readPod false (some c0_4K) 4 ([3,5,4,0],[1,0,0,1,0,1,1,0]) = [] := by decide +kernel
theorem c0_4Bp59 : readPod false (some c0_4K) 4 ([3,5,4,3],[2,0,0,0,0,1,1,0]) = [] := by decide +kernel
theorem c0_4Bp60 : readPod false (some c0_4K) 4 ([3,5,4,5],[2,0,0,1,0,0,1,0]) = [] := by decide +kernel

theorem c0_4Bp61 : readPod false (some c0_4K) 4 ([3,5,4,6],[2,0,0,1,0,1,0,0]) = [] := by decide +kernel
theorem c0_4Bp62 : readPod false (some c0_4K) 4 ([3,5,5,0],[1,0,0,1,1,0,1,0]) = [] := by decide +kernel
theorem c0_4Bp63 : readPod false (some c0_4K) 4 ([3,5,5,3],[2,0,0,0,1,0,1,0]) = [] := by decide +kernel

end CurvedJ3.AuditSheets34
