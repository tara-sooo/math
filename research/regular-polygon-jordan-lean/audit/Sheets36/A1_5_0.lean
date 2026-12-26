import audit.Sheets36.D1_5

namespace CurvedJ3.AuditSheets36
open CurvedJ3.AuditGap CurvedJ3.AuditPort
set_option maxRecDepth 65536
set_option maxHeartbeats 3000000
theorem c1_5Ap0 : readPod true (some c1_5K) 3 ([5,0,0],[0,0,0,0,1,0,0,2]) = [] := by decide +kernel
theorem c1_5Ap1 : readPod true (some c1_5K) 3 ([5,0,4],[1,0,0,0,0,0,0,2]) = [] := by decide +kernel
theorem c1_5Ap2 : readPod true (some c1_5K) 3 ([5,0,7],[1,0,0,0,1,0,0,1]) = [[5,0,7,4,7,0]] := by decide +kernel
theorem c1_5Ap3 : readPod true (some c1_5K) 3 ([5,4,0],[1,0,0,0,0,0,0,2]) = [] := by decide +kernel
theorem c1_5Ap4 : readPod true (some c1_5K) 3 ([5,4,7],[2,0,0,0,0,0,0,1]) = [] := by decide +kernel
theorem c1_5Ap5 : readPod true (some c1_5K) 3 ([5,7,0],[1,0,0,0,1,0,0,1]) = [[5,7,0,4,0,7]] := by decide +kernel
theorem c1_5Ap6 : readPod true (some c1_5K) 3 ([5,7,4],[2,0,0,0,0,0,0,1]) = [] := by decide +kernel
theorem c1_5Ap7 : readPod true (some c1_5K) 3 ([5,7,7],[2,0,0,0,1,0,0,0]) = [] := by decide +kernel

end CurvedJ3.AuditSheets36
