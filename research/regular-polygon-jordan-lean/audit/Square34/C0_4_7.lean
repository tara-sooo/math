import audit.Square34.C0_4_6

namespace CurvedJ3.AuditSheets34
open CurvedJ3.AuditGap CurvedJ3.AuditPort
set_option maxRecDepth 65536
set_option maxHeartbeats 3000000
theorem c0_4Bp64 : readPod false (some c0_4K) 4 ([3,5,5,4],[2,0,0,1,0,0,1,0]) = [] := by decide +kernel
theorem c0_4Bp65 : readPod false (some c0_4K) 4 ([3,5,5,6],[2,0,0,1,1,0,0,0]) = [] := by decide +kernel
theorem c0_4Bp66 : readPod false (some c0_4K) 4 ([3,5,6,0],[1,0,0,1,1,1,0,0]) = [] := by decide +kernel

theorem c0_4Bp67 : readPod false (some c0_4K) 4 ([3,5,6,3],[2,0,0,0,1,1,0,0]) = [] := by decide +kernel
theorem c0_4Bp68 : readPod false (some c0_4K) 4 ([3,5,6,4],[2,0,0,1,0,1,0,0]) = [] := by decide +kernel
theorem c0_4Bp69 : readPod false (some c0_4K) 4 ([3,5,6,5],[2,0,0,1,1,0,0,0]) = [] := by decide +kernel
theorem c0_4Bp70 : readPod false (some c0_4K) 4 ([3,6,0,0],[0,0,0,1,1,2,0,0]) = [] := by decide +kernel

theorem c0_4Bp71 : readPod false (some c0_4K) 4 ([3,6,0,3],[1,0,0,0,1,2,0,0]) = [] := by decide +kernel
theorem c0_4Bp72 : readPod false (some c0_4K) 4 ([3,6,0,4],[1,0,0,1,0,2,0,0]) = [] := by decide +kernel
theorem c0_4Bp73 : readPod false (some c0_4K) 4 ([3,6,0,5],[1,0,0,1,1,1,0,0]) = [] := by decide +kernel

end CurvedJ3.AuditSheets34
