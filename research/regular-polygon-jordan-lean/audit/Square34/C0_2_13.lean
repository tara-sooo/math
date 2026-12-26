import audit.Square34.C0_2_12

namespace CurvedJ3.AuditSheets34
open CurvedJ3.AuditGap CurvedJ3.AuditPort
set_option maxRecDepth 65536
set_option maxHeartbeats 3000000
theorem c0_2Bp120 : readPod false (some c0_2K) 4 ([5,3,0,2],[1,0,0,1,0,1,1,0]) = [] := by decide +kernel
theorem c0_2Bp121 : readPod false (some c0_2K) 4 ([5,3,0,3],[1,0,1,0,0,1,1,0]) = [] := by decide +kernel

theorem c0_2Bp122 : readPod false (some c0_2K) 4 ([5,3,0,5],[1,0,1,1,0,0,1,0]) = [] := by decide +kernel
theorem c0_2Bp123 : readPod false (some c0_2K) 4 ([5,3,0,6],[1,0,1,1,0,1,0,0]) = [] := by decide +kernel

theorem c0_2Bp124 : readPod false (some c0_2K) 4 ([5,3,2,0],[1,0,0,1,0,1,1,0]) = [] := by decide +kernel
theorem c0_2Bp125 : readPod false (some c0_2K) 4 ([5,3,2,3],[2,0,0,0,0,1,1,0]) = [] := by decide +kernel
theorem c0_2Bp126 : readPod false (some c0_2K) 4 ([5,3,2,5],[2,0,0,1,0,0,1,0]) = [] := by decide +kernel

end CurvedJ3.AuditSheets34
