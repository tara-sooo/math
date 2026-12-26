import audit.Square34.C0_2_4

namespace CurvedJ3.AuditSheets34
open CurvedJ3.AuditGap CurvedJ3.AuditPort
set_option maxRecDepth 65536
set_option maxHeartbeats 3000000
theorem c0_2Bp49 : readPod false (some c0_2K) 4 ([3,5,0,0],[0,0,1,1,0,1,1,0]) = [] := by decide +kernel
theorem c0_2Bp50 : readPod false (some c0_2K) 4 ([3,5,0,2],[1,0,0,1,0,1,1,0]) = [[3,5,0,2,0,5,3,6]] := by decide +kernel

theorem c0_2Bp51 : readPod false (some c0_2K) 4 ([3,5,0,3],[1,0,1,0,0,1,1,0]) = [] := by decide +kernel
theorem c0_2Bp52 : readPod false (some c0_2K) 4 ([3,5,0,5],[1,0,1,1,0,0,1,0]) = [] := by decide +kernel

theorem c0_2Bp53 : readPod false (some c0_2K) 4 ([3,5,0,6],[1,0,1,1,0,1,0,0]) = [] := by decide +kernel
theorem c0_2Bp54 : readPod false (some c0_2K) 4 ([3,5,2,0],[1,0,0,1,0,1,1,0]) = [] := by decide +kernel

end CurvedJ3.AuditSheets34
