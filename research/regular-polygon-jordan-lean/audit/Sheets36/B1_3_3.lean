import audit.Sheets36.D1_3

namespace CurvedJ3.AuditSheets36
open CurvedJ3.AuditGap CurvedJ3.AuditPort
set_option maxRecDepth 65536
set_option maxHeartbeats 3000000
theorem c1_3Bp24 : readPod false (some c1_3K) 4 ([5,7,0],[0,0,0,3,0,1,0,0]) = [] := by decide +kernel
theorem c1_3Bp25 : readPod false (some c1_3K) 4 ([5,7,3],[1,0,0,2,0,1,0,0]) = [] := by decide +kernel
theorem c1_3Bp26 : readPod false (some c1_3K) 4 ([5,7,5],[1,0,0,3,0,0,0,0]) = [] := by decide +kernel
theorem c1_3Bp27 : readPod false (some c1_3K) 4 ([7,0,3],[0,0,0,2,0,2,0,0]) = [] := by decide +kernel
theorem c1_3Bp28 : readPod false (some c1_3K) 4 ([7,0,5],[0,0,0,3,0,1,0,0]) = [] := by decide +kernel
theorem c1_3Bp29 : readPod false (some c1_3K) 4 ([7,3,0],[0,0,0,2,0,2,0,0]) = [] := by decide +kernel
theorem c1_3Bp30 : readPod false (some c1_3K) 4 ([7,3,3],[1,0,0,1,0,2,0,0]) = [] := by decide +kernel
theorem c1_3Bp31 : readPod false (some c1_3K) 4 ([7,3,5],[1,0,0,2,0,1,0,0]) = [] := by decide +kernel

end CurvedJ3.AuditSheets36
