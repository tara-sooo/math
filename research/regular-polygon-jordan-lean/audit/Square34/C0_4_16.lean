import audit.Square34.C0_4_15

namespace CurvedJ3.AuditSheets34
open CurvedJ3.AuditGap CurvedJ3.AuditPort
set_option maxRecDepth 65536
set_option maxHeartbeats 3000000
theorem c0_4Bp146 : readPod false (some c0_4K) 4 ([5,5,3,4],[2,0,0,1,0,0,1,0]) = [] := by decide +kernel
theorem c0_4Bp147 : readPod false (some c0_4K) 4 ([5,5,3,6],[2,0,0,1,1,0,0,0]) = [] := by decide +kernel
theorem c0_4Bp148 : readPod false (some c0_4K) 4 ([5,5,4,0],[1,0,0,2,0,0,1,0]) = [] := by decide +kernel
theorem c0_4Bp149 : readPod false (some c0_4K) 4 ([5,5,4,3],[2,0,0,1,0,0,1,0]) = [] := by decide +kernel
theorem c0_4Bp150 : readPod false (some c0_4K) 4 ([5,5,4,6],[2,0,0,2,0,0,0,0]) = [] := by decide +kernel

theorem c0_4Bp151 : readPod false (some c0_4K) 4 ([5,5,6,0],[1,0,0,2,1,0,0,0]) = [] := by decide +kernel
theorem c0_4Bp152 : readPod false (some c0_4K) 4 ([5,5,6,3],[2,0,0,1,1,0,0,0]) = [] := by decide +kernel
theorem c0_4Bp153 : readPod false (some c0_4K) 4 ([5,5,6,4],[2,0,0,2,0,0,0,0]) = [] := by decide +kernel
theorem c0_4Bp154 : readPod false (some c0_4K) 4 ([5,6,0,0],[0,0,0,2,1,1,0,0]) = [] := by decide +kernel

theorem c0_4Bp155 : readPod false (some c0_4K) 4 ([5,6,0,3],[1,0,0,1,1,1,0,0]) = [] := by decide +kernel
theorem c0_4Bp156 : readPod false (some c0_4K) 4 ([5,6,0,4],[1,0,0,2,0,1,0,0]) = [] := by decide +kernel
theorem c0_4Bp157 : readPod false (some c0_4K) 4 ([5,6,0,5],[1,0,0,2,1,0,0,0]) = [] := by decide +kernel

end CurvedJ3.AuditSheets34
