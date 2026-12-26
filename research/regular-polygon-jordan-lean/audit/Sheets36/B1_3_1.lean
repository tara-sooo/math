import audit.Sheets36.D1_3

namespace CurvedJ3.AuditSheets36
open CurvedJ3.AuditGap CurvedJ3.AuditPort
set_option maxRecDepth 65536
set_option maxHeartbeats 3000000
theorem c1_3Bp8 : readPod false (some c1_3K) 4 ([3,5,3],[1,0,0,1,0,1,0,1]) = [] := by decide +kernel
theorem c1_3Bp9 : readPod false (some c1_3K) 4 ([3,5,5],[1,0,0,2,0,0,0,1]) = [] := by decide +kernel
theorem c1_3Bp10 : readPod false (some c1_3K) 4 ([3,5,7],[1,0,0,2,0,1,0,0]) = [] := by decide +kernel
theorem c1_3Bp11 : readPod false (some c1_3K) 4 ([3,7,0],[0,0,0,2,0,2,0,0]) = [] := by decide +kernel
theorem c1_3Bp12 : readPod false (some c1_3K) 4 ([3,7,3],[1,0,0,1,0,2,0,0]) = [] := by decide +kernel
theorem c1_3Bp13 : readPod false (some c1_3K) 4 ([3,7,5],[1,0,0,2,0,1,0,0]) = [] := by decide +kernel
theorem c1_3Bp14 : readPod false (some c1_3K) 4 ([5,0,3],[0,0,0,2,0,1,0,1]) = [] := by decide +kernel
theorem c1_3Bp15 : readPod false (some c1_3K) 4 ([5,0,5],[0,0,0,3,0,0,0,1]) = [] := by decide +kernel

end CurvedJ3.AuditSheets36
