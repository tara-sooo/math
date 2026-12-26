import audit.Sheets36.D1_3

namespace CurvedJ3.AuditSheets36
open CurvedJ3.AuditGap CurvedJ3.AuditPort
set_option maxRecDepth 65536
set_option maxHeartbeats 3000000
theorem c1_3Bp16 : readPod false (some c1_3K) 4 ([5,0,7],[0,0,0,3,0,1,0,0]) = [] := by decide +kernel
theorem c1_3Bp17 : readPod false (some c1_3K) 4 ([5,3,0],[0,0,0,2,0,1,0,1]) = [] := by decide +kernel
theorem c1_3Bp18 : readPod false (some c1_3K) 4 ([5,3,3],[1,0,0,1,0,1,0,1]) = [] := by decide +kernel
theorem c1_3Bp19 : readPod false (some c1_3K) 4 ([5,3,5],[1,0,0,2,0,0,0,1]) = [] := by decide +kernel
theorem c1_3Bp20 : readPod false (some c1_3K) 4 ([5,3,7],[1,0,0,2,0,1,0,0]) = [] := by decide +kernel
theorem c1_3Bp21 : readPod false (some c1_3K) 4 ([5,5,0],[0,0,0,3,0,0,0,1]) = [] := by decide +kernel
theorem c1_3Bp22 : readPod false (some c1_3K) 4 ([5,5,3],[1,0,0,2,0,0,0,1]) = [] := by decide +kernel
theorem c1_3Bp23 : readPod false (some c1_3K) 4 ([5,5,7],[1,0,0,3,0,0,0,0]) = [] := by decide +kernel

end CurvedJ3.AuditSheets36
