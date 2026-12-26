import audit.Square34.C0_2_2

namespace CurvedJ3.AuditSheets34
open CurvedJ3.AuditGap CurvedJ3.AuditPort
set_option maxRecDepth 65536
set_option maxHeartbeats 3000000
theorem c0_2Bp25 : readPod false (some c0_2K) 4 ([3,2,3,0],[1,0,0,0,0,2,1,0]) = [] := by decide +kernel
theorem c0_2Bp26 : readPod false (some c0_2K) 4 ([3,2,3,5],[2,0,0,0,0,1,1,0]) = [[3,2,3,5,0,6,0,5]] := by decide +kernel
theorem c0_2Bp27 : readPod false (some c0_2K) 4 ([3,2,3,6],[2,0,0,0,0,2,0,0]) = [] := by decide +kernel
theorem c0_2Bp28 : readPod false (some c0_2K) 4 ([3,2,5,0],[1,0,0,1,0,1,1,0]) = [[3,2,5,0,6,0,5,3]] := by decide +kernel

theorem c0_2Bp29 : readPod false (some c0_2K) 4 ([3,2,5,3],[2,0,0,0,0,1,1,0]) = [] := by decide +kernel
theorem c0_2Bp30 : readPod false (some c0_2K) 4 ([3,2,5,5],[2,0,0,1,0,0,1,0]) = [] := by decide +kernel
theorem c0_2Bp31 : readPod false (some c0_2K) 4 ([3,2,5,6],[2,0,0,1,0,1,0,0]) = [] := by decide +kernel
theorem c0_2Bp32 : readPod false (some c0_2K) 4 ([3,2,6,0],[1,0,0,1,0,2,0,0]) = [] := by decide +kernel
theorem c0_2Bp33 : readPod false (some c0_2K) 4 ([3,2,6,3],[2,0,0,0,0,2,0,0]) = [] := by decide +kernel

theorem c0_2Bp34 : readPod false (some c0_2K) 4 ([3,2,6,5],[2,0,0,1,0,1,0,0]) = [] := by decide +kernel
theorem c0_2Bp35 : readPod false (some c0_2K) 4 ([3,3,0,0],[0,0,1,0,0,2,1,0]) = [] := by decide +kernel
theorem c0_2Bp36 : readPod false (some c0_2K) 4 ([3,3,0,2],[1,0,0,0,0,2,1,0]) = [] := by decide +kernel

end CurvedJ3.AuditSheets34
