import audit.Square34.C0_2_0

namespace CurvedJ3.AuditSheets34
open CurvedJ3.AuditGap CurvedJ3.AuditPort
set_option maxRecDepth 65536
set_option maxHeartbeats 3000000
theorem c0_2Bp9 : readPod false (some c0_2K) 4 ([3,0,3,2],[1,0,0,0,0,2,1,0]) = [] := by decide +kernel
theorem c0_2Bp10 : readPod false (some c0_2K) 4 ([3,0,3,5],[1,0,1,0,0,1,1,0]) = [[3,0,3,5,0,5,2,6]] := by decide +kernel
theorem c0_2Bp11 : readPod false (some c0_2K) 4 ([3,0,3,6],[1,0,1,0,0,2,0,0]) = [] := by decide +kernel

theorem c0_2Bp12 : readPod false (some c0_2K) 4 ([3,0,5,0],[0,0,1,1,0,1,1,0]) = [[3,0,5,0,2,5,3,6],[3,0,5,0,2,6,3,5],[3,0,5,0,3,5,2,6]] := by decide +kernel
theorem c0_2Bp13 : readPod false (some c0_2K) 4 ([3,0,5,2],[1,0,0,1,0,1,1,0]) = [[3,0,5,2,0,5,3,6],[3,0,5,2,5,0,3,6],[3,0,5,2,6,3,0,5],[3,0,5,2,6,3,5,0]] := by decide +kernel

theorem c0_2Bp14 : readPod false (some c0_2K) 4 ([3,0,5,3],[1,0,1,0,0,1,1,0]) = [[3,0,5,3,5,0,2,6],[3,0,5,3,6,2,0,5]] := by decide +kernel
theorem c0_2Bp15 : readPod false (some c0_2K) 4 ([3,0,5,5],[1,0,1,1,0,0,1,0]) = [] := by decide +kernel

end CurvedJ3.AuditSheets34
