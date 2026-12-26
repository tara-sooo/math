import audit.Square34.C0_12_3

namespace CurvedJ3.AuditSheets34
open CurvedJ3.AuditGap CurvedJ3.AuditPort
set_option maxRecDepth 65536
set_option maxHeartbeats 3000000
theorem c0_12Bp28 : readPod false (some c0_12K) 4 ([5,3,5],[1,0,0,1,1,0,1,0]) = [] := by decide +kernel
theorem c0_12Bp29 : readPod false (some c0_12K) 4 ([5,3,6],[1,0,0,1,1,1,0,0]) = [] := by decide +kernel

theorem c0_12Bp30 : readPod false (some c0_12K) 4 ([5,4,0],[0,0,0,2,0,1,1,0]) = [] := by decide +kernel
theorem c0_12Bp31 : readPod false (some c0_12K) 4 ([5,4,3],[1,0,0,1,0,1,1,0]) = [] := by decide +kernel
theorem c0_12Bp32 : readPod false (some c0_12K) 4 ([5,4,5],[1,0,0,2,0,0,1,0]) = [] := by decide +kernel

theorem c0_12Bp33 : readPod false (some c0_12K) 4 ([5,4,6],[1,0,0,2,0,1,0,0]) = [] := by decide +kernel
theorem c0_12Bp34 : readPod false (some c0_12K) 4 ([5,5,0],[0,0,0,2,1,0,1,0]) = [] := by decide +kernel
theorem c0_12Bp35 : readPod false (some c0_12K) 4 ([5,5,3],[1,0,0,1,1,0,1,0]) = [] := by decide +kernel

end CurvedJ3.AuditSheets34
