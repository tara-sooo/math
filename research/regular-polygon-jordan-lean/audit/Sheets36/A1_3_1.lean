import audit.Sheets36.D1_3

namespace CurvedJ3.AuditSheets36
open CurvedJ3.AuditGap CurvedJ3.AuditPort
set_option maxRecDepth 65536
set_option maxHeartbeats 3000000
theorem c1_3Ap8 : readPod true none 2 ([7,0,5],[0,0,0,0,1,0,0,1]) = [] := by decide +kernel
theorem c1_3Ap9 : readPod true none 2 ([7,0,7],[0,0,0,0,1,1,0,0]) = [] := by decide +kernel
theorem c1_3Ap10 : readPod true none 2 ([7,4,0],[0,0,0,0,0,1,0,1]) = [] := by decide +kernel
theorem c1_3Ap11 : readPod true none 2 ([7,4,5],[1,0,0,0,0,0,0,1]) = [] := by decide +kernel
theorem c1_3Ap12 : readPod true none 2 ([7,4,7],[1,0,0,0,0,1,0,0]) = [] := by decide +kernel
theorem c1_3Ap13 : readPod true none 2 ([7,5,0],[0,0,0,0,1,0,0,1]) = [] := by decide +kernel
theorem c1_3Ap14 : readPod true none 2 ([7,5,4],[1,0,0,0,0,0,0,1]) = [] := by decide +kernel
theorem c1_3Ap15 : readPod true none 2 ([7,5,7],[1,0,0,0,1,0,0,0]) = [] := by decide +kernel

end CurvedJ3.AuditSheets36
