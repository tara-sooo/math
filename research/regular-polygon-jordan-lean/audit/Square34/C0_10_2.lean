import audit.Square34.C0_10_1

namespace CurvedJ3.AuditSheets34
open CurvedJ3.AuditGap CurvedJ3.AuditPort
set_option maxRecDepth 65536
set_option maxHeartbeats 3000000
theorem c0_10Bp14 : readPod false (some c0_10K) 4 ([3,5,3],[1,0,1,0,0,1,1,0]) = [] := by decide +kernel
theorem c0_10Bp15 : readPod false (some c0_10K) 4 ([3,5,5],[1,0,1,1,0,0,1,0]) = [] := by decide +kernel

theorem c0_10Bp16 : readPod false (some c0_10K) 4 ([3,5,6],[1,0,1,1,0,1,0,0]) = [] := by decide +kernel
theorem c0_10Bp17 : readPod false (some c0_10K) 4 ([3,6,0],[0,0,1,1,0,2,0,0]) = [] := by decide +kernel
theorem c0_10Bp18 : readPod false (some c0_10K) 4 ([3,6,2],[1,0,0,1,0,2,0,0]) = [] := by decide +kernel

theorem c0_10Bp19 : readPod false (some c0_10K) 4 ([3,6,3],[1,0,1,0,0,2,0,0]) = [] := by decide +kernel
theorem c0_10Bp20 : readPod false (some c0_10K) 4 ([3,6,5],[1,0,1,1,0,1,0,0]) = [] := by decide +kernel
theorem c0_10Bp21 : readPod false (some c0_10K) 4 ([5,0,2],[0,0,0,2,0,1,1,0]) = [] := by decide +kernel

end CurvedJ3.AuditSheets34
