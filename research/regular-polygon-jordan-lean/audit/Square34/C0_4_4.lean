import audit.Square34.C0_4_3

namespace CurvedJ3.AuditSheets34
open CurvedJ3.AuditGap CurvedJ3.AuditPort
set_option maxRecDepth 65536
set_option maxHeartbeats 3000000
theorem c0_4Bp37 : readPod false (some c0_4K) 4 ([3,4,0,5],[1,0,0,1,0,1,1,0]) = [[3,4,0,5,0,5,3,6]] := by decide +kernel
theorem c0_4Bp38 : readPod false (some c0_4K) 4 ([3,4,0,6],[1,0,0,1,0,2,0,0]) = [[3,4,0,6,0,5,3,5]] := by decide +kernel
theorem c0_4Bp39 : readPod false (some c0_4K) 4 ([3,4,3,0],[1,0,0,0,0,2,1,0]) = [] := by decide +kernel

theorem c0_4Bp40 : readPod false (some c0_4K) 4 ([3,4,3,5],[2,0,0,0,0,1,1,0]) = [[3,4,3,5,0,6,0,5]] := by decide +kernel
theorem c0_4Bp41 : readPod false (some c0_4K) 4 ([3,4,3,6],[2,0,0,0,0,2,0,0]) = [] := by decide +kernel
theorem c0_4Bp42 : readPod false (some c0_4K) 4 ([3,4,5,0],[1,0,0,1,0,1,1,0]) = [] := by decide +kernel
theorem c0_4Bp43 : readPod false (some c0_4K) 4 ([3,4,5,3],[2,0,0,0,0,1,1,0]) = [] := by decide +kernel

theorem c0_4Bp44 : readPod false (some c0_4K) 4 ([3,4,5,5],[2,0,0,1,0,0,1,0]) = [] := by decide +kernel
theorem c0_4Bp45 : readPod false (some c0_4K) 4 ([3,4,5,6],[2,0,0,1,0,1,0,0]) = [] := by decide +kernel
theorem c0_4Bp46 : readPod false (some c0_4K) 4 ([3,4,6,0],[1,0,0,1,0,2,0,0]) = [] := by decide +kernel
theorem c0_4Bp47 : readPod false (some c0_4K) 4 ([3,4,6,3],[2,0,0,0,0,2,0,0]) = [] := by decide +kernel
theorem c0_4Bp48 : readPod false (some c0_4K) 4 ([3,4,6,5],[2,0,0,1,0,1,0,0]) = [] := by decide +kernel

end CurvedJ3.AuditSheets34
