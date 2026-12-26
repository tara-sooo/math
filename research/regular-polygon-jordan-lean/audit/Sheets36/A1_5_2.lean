import audit.Sheets36.D1_5

namespace CurvedJ3.AuditSheets36
open CurvedJ3.AuditGap CurvedJ3.AuditPort
set_option maxRecDepth 65536
set_option maxHeartbeats 3000000
theorem c1_5Ap16 : readPod true (some c1_5K) 3 ([7,5,4],[2,0,0,0,0,0,0,1]) = [] := by decide +kernel
theorem c1_5Ap17 : readPod true (some c1_5K) 3 ([7,5,7],[2,0,0,0,1,0,0,0]) = [] := by decide +kernel
theorem c1_5Ap18 : readPod true (some c1_5K) 3 ([7,7,0],[1,0,0,0,1,1,0,0]) = [] := by decide +kernel
theorem c1_5Ap19 : readPod true (some c1_5K) 3 ([7,7,4],[2,0,0,0,0,1,0,0]) = [] := by decide +kernel
theorem c1_5Ap20 : readPod true (some c1_5K) 3 ([7,7,5],[2,0,0,0,1,0,0,0]) = [] := by decide +kernel

end CurvedJ3.AuditSheets36
