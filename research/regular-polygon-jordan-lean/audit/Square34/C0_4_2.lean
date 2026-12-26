import audit.Square34.C0_4_1

namespace CurvedJ3.AuditSheets34
open CurvedJ3.AuditGap CurvedJ3.AuditPort
set_option maxRecDepth 65536
set_option maxHeartbeats 3000000
theorem c0_4Bp16 : readPod false (some c0_4K) 4 ([3,0,5,6],[1,0,0,1,1,1,0,0]) = [[3,0,5,6,5,0,3,4]] := by decide +kernel
theorem c0_4Bp17 : readPod false (some c0_4K) 4 ([3,0,6,0],[0,0,0,1,1,2,0,0]) = [[3,0,6,0,3,4,5,5],[3,0,6,0,3,5,4,5]] := by decide +kernel
theorem c0_4Bp18 : readPod false (some c0_4K) 4 ([3,0,6,3],[1,0,0,0,1,2,0,0]) = [] := by decide +kernel

theorem c0_4Bp19 : readPod false (some c0_4K) 4 ([3,0,6,4],[1,0,0,1,0,2,0,0]) = [] := by decide +kernel
theorem c0_4Bp20 : readPod false (some c0_4K) 4 ([3,0,6,5],[1,0,0,1,1,1,0,0]) = [] := by decide +kernel
theorem c0_4Bp21 : readPod false (some c0_4K) 4 ([3,3,0,0],[0,0,0,0,1,2,1,0]) = [] := by decide +kernel

theorem c0_4Bp22 : readPod false (some c0_4K) 4 ([3,3,0,4],[1,0,0,0,0,2,1,0]) = [] := by decide +kernel
theorem c0_4Bp23 : readPod false (some c0_4K) 4 ([3,3,0,5],[1,0,0,0,1,1,1,0]) = [] := by decide +kernel
theorem c0_4Bp24 : readPod false (some c0_4K) 4 ([3,3,0,6],[1,0,0,0,1,2,0,0]) = [] := by decide +kernel

end CurvedJ3.AuditSheets34
