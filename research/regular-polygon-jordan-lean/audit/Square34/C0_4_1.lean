import audit.Square34.C0_4_0

namespace CurvedJ3.AuditSheets34
open CurvedJ3.AuditGap CurvedJ3.AuditPort
set_option maxRecDepth 65536
set_option maxHeartbeats 3000000
theorem c0_4Bp9 : readPod false (some c0_4K) 4 ([3,0,4,3],[1,0,0,0,0,2,1,0]) = [[3,0,4,3,0,5,6,5],[3,0,4,3,5,6,5,0]] := by decide +kernel
theorem c0_4Bp10 : readPod false (some c0_4K) 4 ([3,0,4,5],[1,0,0,1,0,1,1,0]) = [[3,0,4,5,5,0,3,6]] := by decide +kernel
theorem c0_4Bp11 : readPod false (some c0_4K) 4 ([3,0,4,6],[1,0,0,1,0,2,0,0]) = [[3,0,4,6,5,0,3,5],[3,0,4,6,5,3,0,5],[3,0,4,6,5,3,5,0]] := by decide +kernel

theorem c0_4Bp12 : readPod false (some c0_4K) 4 ([3,0,5,0],[0,0,0,1,1,1,1,0]) = [[3,0,5,0,3,4,6,5]] := by decide +kernel
theorem c0_4Bp13 : readPod false (some c0_4K) 4 ([3,0,5,3],[1,0,0,0,1,1,1,0]) = [[3,0,5,3,0,5,6,4],[3,0,5,3,4,6,5,0]] := by decide +kernel

theorem c0_4Bp14 : readPod false (some c0_4K) 4 ([3,0,5,4],[1,0,0,1,0,1,1,0]) = [[3,0,5,4,5,0,3,6]] := by decide +kernel
theorem c0_4Bp15 : readPod false (some c0_4K) 4 ([3,0,5,5],[1,0,0,1,1,0,1,0]) = [] := by decide +kernel

end CurvedJ3.AuditSheets34
