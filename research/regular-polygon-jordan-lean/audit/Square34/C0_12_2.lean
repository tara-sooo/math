import audit.Square34.C0_12_1

namespace CurvedJ3.AuditSheets34
open CurvedJ3.AuditGap CurvedJ3.AuditPort
set_option maxRecDepth 65536
set_option maxHeartbeats 3000000
theorem c0_12Bp14 : readPod false (some c0_12K) 4 ([3,5,4],[1,0,0,1,0,1,1,0]) = [] := by decide +kernel
theorem c0_12Bp15 : readPod false (some c0_12K) 4 ([3,5,5],[1,0,0,1,1,0,1,0]) = [] := by decide +kernel

theorem c0_12Bp16 : readPod false (some c0_12K) 4 ([3,5,6],[1,0,0,1,1,1,0,0]) = [] := by decide +kernel
theorem c0_12Bp17 : readPod false (some c0_12K) 4 ([3,6,0],[0,0,0,1,1,2,0,0]) = [] := by decide +kernel
theorem c0_12Bp18 : readPod false (some c0_12K) 4 ([3,6,3],[1,0,0,0,1,2,0,0]) = [] := by decide +kernel

theorem c0_12Bp19 : readPod false (some c0_12K) 4 ([3,6,4],[1,0,0,1,0,2,0,0]) = [] := by decide +kernel
theorem c0_12Bp20 : readPod false (some c0_12K) 4 ([3,6,5],[1,0,0,1,1,1,0,0]) = [] := by decide +kernel

end CurvedJ3.AuditSheets34
