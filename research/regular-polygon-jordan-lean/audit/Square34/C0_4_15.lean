import audit.Square34.C0_4_14

namespace CurvedJ3.AuditSheets34
open CurvedJ3.AuditGap CurvedJ3.AuditPort
set_option maxRecDepth 65536
set_option maxHeartbeats 3000000
theorem c0_4Bp135 : readPod false (some c0_4K) 4 ([5,4,5,3],[2,0,0,1,0,0,1,0]) = [] := by decide +kernel
theorem c0_4Bp136 : readPod false (some c0_4K) 4 ([5,4,5,6],[2,0,0,2,0,0,0,0]) = [] := by decide +kernel
theorem c0_4Bp137 : readPod false (some c0_4K) 4 ([5,4,6,0],[1,0,0,2,0,1,0,0]) = [] := by decide +kernel
theorem c0_4Bp138 : readPod false (some c0_4K) 4 ([5,4,6,3],[2,0,0,1,0,1,0,0]) = [] := by decide +kernel
theorem c0_4Bp139 : readPod false (some c0_4K) 4 ([5,4,6,5],[2,0,0,2,0,0,0,0]) = [] := by decide +kernel

theorem c0_4Bp140 : readPod false (some c0_4K) 4 ([5,5,0,0],[0,0,0,2,1,0,1,0]) = [] := by decide +kernel
theorem c0_4Bp141 : readPod false (some c0_4K) 4 ([5,5,0,3],[1,0,0,1,1,0,1,0]) = [] := by decide +kernel
theorem c0_4Bp142 : readPod false (some c0_4K) 4 ([5,5,0,4],[1,0,0,2,0,0,1,0]) = [] := by decide +kernel

theorem c0_4Bp143 : readPod false (some c0_4K) 4 ([5,5,0,6],[1,0,0,2,1,0,0,0]) = [] := by decide +kernel
theorem c0_4Bp144 : readPod false (some c0_4K) 4 ([5,5,3,0],[1,0,0,1,1,0,1,0]) = [] := by decide +kernel
theorem c0_4Bp145 : readPod false (some c0_4K) 4 ([5,5,3,3],[2,0,0,0,1,0,1,0]) = [] := by decide +kernel

end CurvedJ3.AuditSheets34
