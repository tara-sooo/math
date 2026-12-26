import audit.Sheets36.D1_3

namespace CurvedJ3.AuditSheets36
open CurvedJ3.AuditGap CurvedJ3.AuditPort
set_option maxRecDepth 65536
set_option maxHeartbeats 3000000
theorem c1_3Bp0 : readPod false (some c1_3K) 4 ([3,0,3],[0,0,0,1,0,2,0,1]) = [] := by decide +kernel
theorem c1_3Bp1 : readPod false (some c1_3K) 4 ([3,0,5],[0,0,0,2,0,1,0,1]) = [] := by decide +kernel
theorem c1_3Bp2 : readPod false (some c1_3K) 4 ([3,0,7],[0,0,0,2,0,2,0,0]) = [] := by decide +kernel
theorem c1_3Bp3 : readPod false (some c1_3K) 4 ([3,3,0],[0,0,0,1,0,2,0,1]) = [] := by decide +kernel
theorem c1_3Bp4 : readPod false (some c1_3K) 4 ([3,3,3],[1,0,0,0,0,2,0,1]) = [[3,3,3,5,0,7,5]] := by decide +kernel
theorem c1_3Bp5 : readPod false (some c1_3K) 4 ([3,3,5],[1,0,0,1,0,1,0,1]) = [] := by decide +kernel
theorem c1_3Bp6 : readPod false (some c1_3K) 4 ([3,3,7],[1,0,0,1,0,2,0,0]) = [] := by decide +kernel
theorem c1_3Bp7 : readPod false (some c1_3K) 4 ([3,5,0],[0,0,0,2,0,1,0,1]) = [] := by decide +kernel

end CurvedJ3.AuditSheets36
