import audit.Square34.C0_10_2

namespace CurvedJ3.AuditSheets34
open CurvedJ3.AuditGap CurvedJ3.AuditPort
set_option maxRecDepth 65536
set_option maxHeartbeats 3000000
theorem c0_10Bp22 : readPod false (some c0_10K) 4 ([5,0,3],[0,0,1,1,0,1,1,0]) = [] := by decide +kernel
theorem c0_10Bp23 : readPod false (some c0_10K) 4 ([5,0,5],[0,0,1,2,0,0,1,0]) = [] := by decide +kernel
theorem c0_10Bp24 : readPod false (some c0_10K) 4 ([5,0,6],[0,0,1,2,0,1,0,0]) = [] := by decide +kernel

theorem c0_10Bp25 : readPod false (some c0_10K) 4 ([5,2,0],[0,0,0,2,0,1,1,0]) = [] := by decide +kernel
theorem c0_10Bp26 : readPod false (some c0_10K) 4 ([5,2,3],[1,0,0,1,0,1,1,0]) = [] := by decide +kernel
theorem c0_10Bp27 : readPod false (some c0_10K) 4 ([5,2,5],[1,0,0,2,0,0,1,0]) = [] := by decide +kernel

theorem c0_10Bp28 : readPod false (some c0_10K) 4 ([5,2,6],[1,0,0,2,0,1,0,0]) = [] := by decide +kernel
theorem c0_10Bp29 : readPod false (some c0_10K) 4 ([5,3,0],[0,0,1,1,0,1,1,0]) = [] := by decide +kernel

end CurvedJ3.AuditSheets34
