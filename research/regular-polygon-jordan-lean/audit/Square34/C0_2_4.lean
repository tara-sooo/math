import audit.Square34.C0_2_3

namespace CurvedJ3.AuditSheets34
open CurvedJ3.AuditGap CurvedJ3.AuditPort
set_option maxRecDepth 65536
set_option maxHeartbeats 3000000
theorem c0_2Bp37 : readPod false (some c0_2K) 4 ([3,3,0,5],[1,0,1,0,0,1,1,0]) = [] := by decide +kernel
theorem c0_2Bp38 : readPod false (some c0_2K) 4 ([3,3,0,6],[1,0,1,0,0,2,0,0]) = [] := by decide +kernel
theorem c0_2Bp39 : readPod false (some c0_2K) 4 ([3,3,2,0],[1,0,0,0,0,2,1,0]) = [] := by decide +kernel

theorem c0_2Bp40 : readPod false (some c0_2K) 4 ([3,3,2,5],[2,0,0,0,0,1,1,0]) = [] := by decide +kernel
theorem c0_2Bp41 : readPod false (some c0_2K) 4 ([3,3,2,6],[2,0,0,0,0,2,0,0]) = [] := by decide +kernel
theorem c0_2Bp42 : readPod false (some c0_2K) 4 ([3,3,5,0],[1,0,1,0,0,1,1,0]) = [] := by decide +kernel
theorem c0_2Bp43 : readPod false (some c0_2K) 4 ([3,3,5,2],[2,0,0,0,0,1,1,0]) = [] := by decide +kernel

theorem c0_2Bp44 : readPod false (some c0_2K) 4 ([3,3,5,5],[2,0,1,0,0,0,1,0]) = [] := by decide +kernel
theorem c0_2Bp45 : readPod false (some c0_2K) 4 ([3,3,5,6],[2,0,1,0,0,1,0,0]) = [] := by decide +kernel
theorem c0_2Bp46 : readPod false (some c0_2K) 4 ([3,3,6,0],[1,0,1,0,0,2,0,0]) = [] := by decide +kernel
theorem c0_2Bp47 : readPod false (some c0_2K) 4 ([3,3,6,2],[2,0,0,0,0,2,0,0]) = [] := by decide +kernel
theorem c0_2Bp48 : readPod false (some c0_2K) 4 ([3,3,6,5],[2,0,1,0,0,1,0,0]) = [] := by decide +kernel

end CurvedJ3.AuditSheets34
