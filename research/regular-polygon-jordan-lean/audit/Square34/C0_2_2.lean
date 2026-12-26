import audit.Square34.C0_2_1

namespace CurvedJ3.AuditSheets34
open CurvedJ3.AuditGap CurvedJ3.AuditPort
set_option maxRecDepth 65536
set_option maxHeartbeats 3000000
theorem c0_2Bp16 : readPod false (some c0_2K) 4 ([3,0,5,6],[1,0,1,1,0,1,0,0]) = [[3,0,5,6,5,0,2,3],[3,0,5,6,5,0,3,2]] := by decide +kernel
theorem c0_2Bp17 : readPod false (some c0_2K) 4 ([3,0,6,0],[0,0,1,1,0,2,0,0]) = [[3,0,6,0,2,5,3,5],[3,0,6,0,3,5,2,5]] := by decide +kernel
theorem c0_2Bp18 : readPod false (some c0_2K) 4 ([3,0,6,2],[1,0,0,1,0,2,0,0]) = [] := by decide +kernel

theorem c0_2Bp19 : readPod false (some c0_2K) 4 ([3,0,6,3],[1,0,1,0,0,2,0,0]) = [] := by decide +kernel
theorem c0_2Bp20 : readPod false (some c0_2K) 4 ([3,0,6,5],[1,0,1,1,0,1,0,0]) = [] := by decide +kernel
theorem c0_2Bp21 : readPod false (some c0_2K) 4 ([3,2,0,0],[0,0,0,1,0,2,1,0]) = [] := by decide +kernel

theorem c0_2Bp22 : readPod false (some c0_2K) 4 ([3,2,0,3],[1,0,0,0,0,2,1,0]) = [] := by decide +kernel
theorem c0_2Bp23 : readPod false (some c0_2K) 4 ([3,2,0,5],[1,0,0,1,0,1,1,0]) = [] := by decide +kernel
theorem c0_2Bp24 : readPod false (some c0_2K) 4 ([3,2,0,6],[1,0,0,1,0,2,0,0]) = [] := by decide +kernel

end CurvedJ3.AuditSheets34
