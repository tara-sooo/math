import audit.Square34.C0_4_2

namespace CurvedJ3.AuditSheets34
open CurvedJ3.AuditGap CurvedJ3.AuditPort
set_option maxRecDepth 65536
set_option maxHeartbeats 3000000
theorem c0_4Bp25 : readPod false (some c0_4K) 4 ([3,3,4,0],[1,0,0,0,0,2,1,0]) = [] := by decide +kernel
theorem c0_4Bp26 : readPod false (some c0_4K) 4 ([3,3,4,5],[2,0,0,0,0,1,1,0]) = [] := by decide +kernel
theorem c0_4Bp27 : readPod false (some c0_4K) 4 ([3,3,4,6],[2,0,0,0,0,2,0,0]) = [] := by decide +kernel
theorem c0_4Bp28 : readPod false (some c0_4K) 4 ([3,3,5,0],[1,0,0,0,1,1,1,0]) = [] := by decide +kernel

theorem c0_4Bp29 : readPod false (some c0_4K) 4 ([3,3,5,4],[2,0,0,0,0,1,1,0]) = [] := by decide +kernel
theorem c0_4Bp30 : readPod false (some c0_4K) 4 ([3,3,5,5],[2,0,0,0,1,0,1,0]) = [] := by decide +kernel
theorem c0_4Bp31 : readPod false (some c0_4K) 4 ([3,3,5,6],[2,0,0,0,1,1,0,0]) = [] := by decide +kernel
theorem c0_4Bp32 : readPod false (some c0_4K) 4 ([3,3,6,0],[1,0,0,0,1,2,0,0]) = [] := by decide +kernel
theorem c0_4Bp33 : readPod false (some c0_4K) 4 ([3,3,6,4],[2,0,0,0,0,2,0,0]) = [] := by decide +kernel

theorem c0_4Bp34 : readPod false (some c0_4K) 4 ([3,3,6,5],[2,0,0,0,1,1,0,0]) = [] := by decide +kernel
theorem c0_4Bp35 : readPod false (some c0_4K) 4 ([3,4,0,0],[0,0,0,1,0,2,1,0]) = [] := by decide +kernel
theorem c0_4Bp36 : readPod false (some c0_4K) 4 ([3,4,0,3],[1,0,0,0,0,2,1,0]) = [] := by decide +kernel

end CurvedJ3.AuditSheets34
