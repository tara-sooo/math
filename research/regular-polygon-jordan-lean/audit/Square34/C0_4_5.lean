import audit.Square34.C0_4_4

namespace CurvedJ3.AuditSheets34
open CurvedJ3.AuditGap CurvedJ3.AuditPort
set_option maxRecDepth 65536
set_option maxHeartbeats 3000000
theorem c0_4Bp49 : readPod false (some c0_4K) 4 ([3,5,0,0],[0,0,0,1,1,1,1,0]) = [] := by decide +kernel
theorem c0_4Bp50 : readPod false (some c0_4K) 4 ([3,5,0,3],[1,0,0,0,1,1,1,0]) = [] := by decide +kernel

theorem c0_4Bp51 : readPod false (some c0_4K) 4 ([3,5,0,4],[1,0,0,1,0,1,1,0]) = [[3,5,0,4,0,5,3,6]] := by decide +kernel
theorem c0_4Bp52 : readPod false (some c0_4K) 4 ([3,5,0,5],[1,0,0,1,1,0,1,0]) = [] := by decide +kernel

theorem c0_4Bp53 : readPod false (some c0_4K) 4 ([3,5,0,6],[1,0,0,1,1,1,0,0]) = [] := by decide +kernel
theorem c0_4Bp54 : readPod false (some c0_4K) 4 ([3,5,3,0],[1,0,0,0,1,1,1,0]) = [] := by decide +kernel

end CurvedJ3.AuditSheets34
