import audit.Square34.C0_6_0

namespace CurvedJ3.AuditSheets34
open CurvedJ3.AuditGap CurvedJ3.AuditPort
set_option maxRecDepth 65536
set_option maxHeartbeats 3000000
theorem c0_6Bp7 : readPod false (some c0_6K) 4 ([3,5,0],[1,0,0,1,0,1,1,0]) = [] := by decide +kernel
theorem c0_6Bp8 : readPod false (some c0_6K) 4 ([3,5,3],[2,0,0,0,0,1,1,0]) = [] := by decide +kernel
theorem c0_6Bp9 : readPod false (some c0_6K) 4 ([3,5,5],[2,0,0,1,0,0,1,0]) = [] := by decide +kernel

theorem c0_6Bp10 : readPod false (some c0_6K) 4 ([3,5,6],[2,0,0,1,0,1,0,0]) = [] := by decide +kernel
theorem c0_6Bp11 : readPod false (some c0_6K) 4 ([3,6,0],[1,0,0,1,0,2,0,0]) = [] := by decide +kernel
theorem c0_6Bp12 : readPod false (some c0_6K) 4 ([3,6,3],[2,0,0,0,0,2,0,0]) = [] := by decide +kernel
theorem c0_6Bp13 : readPod false (some c0_6K) 4 ([3,6,5],[2,0,0,1,0,1,0,0]) = [] := by decide +kernel
theorem c0_6Bp14 : readPod false (some c0_6K) 4 ([5,0,0],[0,0,0,2,0,1,1,0]) = [] := by decide +kernel

theorem c0_6Bp15 : readPod false (some c0_6K) 4 ([5,0,3],[1,0,0,1,0,1,1,0]) = [] := by decide +kernel
theorem c0_6Bp16 : readPod false (some c0_6K) 4 ([5,0,5],[1,0,0,2,0,0,1,0]) = [] := by decide +kernel
theorem c0_6Bp17 : readPod false (some c0_6K) 4 ([5,0,6],[1,0,0,2,0,1,0,0]) = [] := by decide +kernel

end CurvedJ3.AuditSheets34
