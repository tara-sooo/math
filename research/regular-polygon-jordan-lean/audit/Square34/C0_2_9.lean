import audit.Square34.C0_2_8

namespace CurvedJ3.AuditSheets34
open CurvedJ3.AuditGap CurvedJ3.AuditPort
set_option maxRecDepth 65536
set_option maxHeartbeats 3000000
theorem c0_2Bp85 : readPod false (some c0_2K) 4 ([5,0,0,3],[0,0,1,1,0,1,1,0]) = [] := by decide +kernel
theorem c0_2Bp86 : readPod false (some c0_2K) 4 ([5,0,0,5],[0,0,1,2,0,0,1,0]) = [] := by decide +kernel
theorem c0_2Bp87 : readPod false (some c0_2K) 4 ([5,0,0,6],[0,0,1,2,0,1,0,0]) = [] := by decide +kernel

theorem c0_2Bp88 : readPod false (some c0_2K) 4 ([5,0,2,0],[0,0,0,2,0,1,1,0]) = [] := by decide +kernel
theorem c0_2Bp89 : readPod false (some c0_2K) 4 ([5,0,2,3],[1,0,0,1,0,1,1,0]) = [] := by decide +kernel
theorem c0_2Bp90 : readPod false (some c0_2K) 4 ([5,0,2,5],[1,0,0,2,0,0,1,0]) = [] := by decide +kernel

theorem c0_2Bp91 : readPod false (some c0_2K) 4 ([5,0,2,6],[1,0,0,2,0,1,0,0]) = [] := by decide +kernel
theorem c0_2Bp92 : readPod false (some c0_2K) 4 ([5,0,3,0],[0,0,1,1,0,1,1,0]) = [] := by decide +kernel

end CurvedJ3.AuditSheets34
