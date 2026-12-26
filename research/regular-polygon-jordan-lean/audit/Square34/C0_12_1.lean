import audit.Square34.C0_12_0

namespace CurvedJ3.AuditSheets34
open CurvedJ3.AuditGap CurvedJ3.AuditPort
set_option maxRecDepth 65536
set_option maxHeartbeats 3000000
theorem c0_12Bp6 : readPod false (some c0_12K) 4 ([3,3,5],[1,0,0,0,1,1,1,0]) = [] := by decide +kernel
theorem c0_12Bp7 : readPod false (some c0_12K) 4 ([3,3,6],[1,0,0,0,1,2,0,0]) = [] := by decide +kernel
theorem c0_12Bp8 : readPod false (some c0_12K) 4 ([3,4,0],[0,0,0,1,0,2,1,0]) = [] := by decide +kernel

theorem c0_12Bp9 : readPod false (some c0_12K) 4 ([3,4,3],[1,0,0,0,0,2,1,0]) = [] := by decide +kernel
theorem c0_12Bp10 : readPod false (some c0_12K) 4 ([3,4,5],[1,0,0,1,0,1,1,0]) = [] := by decide +kernel
theorem c0_12Bp11 : readPod false (some c0_12K) 4 ([3,4,6],[1,0,0,1,0,2,0,0]) = [] := by decide +kernel

theorem c0_12Bp12 : readPod false (some c0_12K) 4 ([3,5,0],[0,0,0,1,1,1,1,0]) = [] := by decide +kernel
theorem c0_12Bp13 : readPod false (some c0_12K) 4 ([3,5,3],[1,0,0,0,1,1,1,0]) = [] := by decide +kernel

end CurvedJ3.AuditSheets34
