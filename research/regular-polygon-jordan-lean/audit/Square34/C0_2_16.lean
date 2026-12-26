import audit.Square34.C0_2_15

namespace CurvedJ3.AuditSheets34
open CurvedJ3.AuditGap CurvedJ3.AuditPort
set_option maxRecDepth 65536
set_option maxHeartbeats 3000000
theorem c0_2Bp145 : readPod false (some c0_2K) 4 ([5,5,2,3],[2,0,0,1,0,0,1,0]) = [] := by decide +kernel
theorem c0_2Bp146 : readPod false (some c0_2K) 4 ([5,5,2,6],[2,0,0,2,0,0,0,0]) = [] := by decide +kernel
theorem c0_2Bp147 : readPod false (some c0_2K) 4 ([5,5,3,0],[1,0,1,1,0,0,1,0]) = [] := by decide +kernel
theorem c0_2Bp148 : readPod false (some c0_2K) 4 ([5,5,3,2],[2,0,0,1,0,0,1,0]) = [] := by decide +kernel

theorem c0_2Bp149 : readPod false (some c0_2K) 4 ([5,5,3,3],[2,0,1,0,0,0,1,0]) = [] := by decide +kernel
theorem c0_2Bp150 : readPod false (some c0_2K) 4 ([5,5,3,6],[2,0,1,1,0,0,0,0]) = [] := by decide +kernel
theorem c0_2Bp151 : readPod false (some c0_2K) 4 ([5,5,6,0],[1,0,1,2,0,0,0,0]) = [] := by decide +kernel
theorem c0_2Bp152 : readPod false (some c0_2K) 4 ([5,5,6,2],[2,0,0,2,0,0,0,0]) = [] := by decide +kernel
theorem c0_2Bp153 : readPod false (some c0_2K) 4 ([5,5,6,3],[2,0,1,1,0,0,0,0]) = [] := by decide +kernel

theorem c0_2Bp154 : readPod false (some c0_2K) 4 ([5,6,0,0],[0,0,1,2,0,1,0,0]) = [] := by decide +kernel
theorem c0_2Bp155 : readPod false (some c0_2K) 4 ([5,6,0,2],[1,0,0,2,0,1,0,0]) = [] := by decide +kernel
theorem c0_2Bp156 : readPod false (some c0_2K) 4 ([5,6,0,3],[1,0,1,1,0,1,0,0]) = [] := by decide +kernel

end CurvedJ3.AuditSheets34
