import audit.Sheets36.D1_5

namespace CurvedJ3.AuditSheets36
open CurvedJ3.AuditGap CurvedJ3.AuditPort
set_option maxRecDepth 65536
set_option maxHeartbeats 3000000
theorem c1_5Ap8 : readPod true (some c1_5K) 3 ([7,0,0],[0,0,0,0,1,1,0,1]) = [] := by decide +kernel
theorem c1_5Ap9 : readPod true (some c1_5K) 3 ([7,0,4],[1,0,0,0,0,1,0,1]) = [] := by decide +kernel
theorem c1_5Ap10 : readPod true (some c1_5K) 3 ([7,0,5],[1,0,0,0,1,0,0,1]) = [] := by decide +kernel
theorem c1_5Ap11 : readPod true (some c1_5K) 3 ([7,0,7],[1,0,0,0,1,1,0,0]) = [] := by decide +kernel
theorem c1_5Ap12 : readPod true (some c1_5K) 3 ([7,4,0],[1,0,0,0,0,1,0,1]) = [] := by decide +kernel
theorem c1_5Ap13 : readPod true (some c1_5K) 3 ([7,4,5],[2,0,0,0,0,0,0,1]) = [] := by decide +kernel
theorem c1_5Ap14 : readPod true (some c1_5K) 3 ([7,4,7],[2,0,0,0,0,1,0,0]) = [] := by decide +kernel
theorem c1_5Ap15 : readPod true (some c1_5K) 3 ([7,5,0],[1,0,0,0,1,0,0,1]) = [] := by decide +kernel

end CurvedJ3.AuditSheets36
