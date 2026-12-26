import audit.Square34.C0_12_2

namespace CurvedJ3.AuditSheets34
open CurvedJ3.AuditGap CurvedJ3.AuditPort
set_option maxRecDepth 65536
set_option maxHeartbeats 3000000
theorem c0_12Bp21 : readPod false (some c0_12K) 4 ([5,0,3],[0,0,0,1,1,1,1,0]) = [] := by decide +kernel
theorem c0_12Bp22 : readPod false (some c0_12K) 4 ([5,0,4],[0,0,0,2,0,1,1,0]) = [] := by decide +kernel
theorem c0_12Bp23 : readPod false (some c0_12K) 4 ([5,0,5],[0,0,0,2,1,0,1,0]) = [] := by decide +kernel

theorem c0_12Bp24 : readPod false (some c0_12K) 4 ([5,0,6],[0,0,0,2,1,1,0,0]) = [] := by decide +kernel
theorem c0_12Bp25 : readPod false (some c0_12K) 4 ([5,3,0],[0,0,0,1,1,1,1,0]) = [] := by decide +kernel

theorem c0_12Bp26 : readPod false (some c0_12K) 4 ([5,3,3],[1,0,0,0,1,1,1,0]) = [] := by decide +kernel
theorem c0_12Bp27 : readPod false (some c0_12K) 4 ([5,3,4],[1,0,0,1,0,1,1,0]) = [] := by decide +kernel

end CurvedJ3.AuditSheets34
