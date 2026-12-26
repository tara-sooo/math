import audit.Square34.C0_10_3

namespace CurvedJ3.AuditSheets34
open CurvedJ3.AuditGap CurvedJ3.AuditPort
set_option maxRecDepth 65536
set_option maxHeartbeats 3000000
theorem c0_10Bp30 : readPod false (some c0_10K) 4 ([5,3,2],[1,0,0,1,0,1,1,0]) = [] := by decide +kernel
theorem c0_10Bp31 : readPod false (some c0_10K) 4 ([5,3,3],[1,0,1,0,0,1,1,0]) = [] := by decide +kernel

theorem c0_10Bp32 : readPod false (some c0_10K) 4 ([5,3,5],[1,0,1,1,0,0,1,0]) = [] := by decide +kernel
theorem c0_10Bp33 : readPod false (some c0_10K) 4 ([5,3,6],[1,0,1,1,0,1,0,0]) = [] := by decide +kernel

theorem c0_10Bp34 : readPod false (some c0_10K) 4 ([5,5,0],[0,0,1,2,0,0,1,0]) = [] := by decide +kernel
theorem c0_10Bp35 : readPod false (some c0_10K) 4 ([5,5,2],[1,0,0,2,0,0,1,0]) = [] := by decide +kernel
theorem c0_10Bp36 : readPod false (some c0_10K) 4 ([5,5,3],[1,0,1,1,0,0,1,0]) = [] := by decide +kernel

end CurvedJ3.AuditSheets34
