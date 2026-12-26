import audit.Square34.C0_10_0

namespace CurvedJ3.AuditSheets34
open CurvedJ3.AuditGap CurvedJ3.AuditPort
set_option maxRecDepth 65536
set_option maxHeartbeats 3000000
theorem c0_10Bp6 : readPod false (some c0_10K) 4 ([3,2,5],[1,0,0,1,0,1,1,0]) = [[3,2,5,0,6,5,3],[3,2,5,6,0,5,3]] := by decide +kernel
theorem c0_10Bp7 : readPod false (some c0_10K) 4 ([3,2,6],[1,0,0,1,0,2,0,0]) = [] := by decide +kernel
theorem c0_10Bp8 : readPod false (some c0_10K) 4 ([3,3,0],[0,0,1,0,0,2,1,0]) = [] := by decide +kernel

theorem c0_10Bp9 : readPod false (some c0_10K) 4 ([3,3,2],[1,0,0,0,0,2,1,0]) = [] := by decide +kernel
theorem c0_10Bp10 : readPod false (some c0_10K) 4 ([3,3,5],[1,0,1,0,0,1,1,0]) = [] := by decide +kernel
theorem c0_10Bp11 : readPod false (some c0_10K) 4 ([3,3,6],[1,0,1,0,0,2,0,0]) = [] := by decide +kernel

theorem c0_10Bp12 : readPod false (some c0_10K) 4 ([3,5,0],[0,0,1,1,0,1,1,0]) = [] := by decide +kernel
theorem c0_10Bp13 : readPod false (some c0_10K) 4 ([3,5,2],[1,0,0,1,0,1,1,0]) = [] := by decide +kernel

end CurvedJ3.AuditSheets34
