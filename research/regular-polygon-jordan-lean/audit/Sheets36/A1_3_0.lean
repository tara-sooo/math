import audit.Sheets36.D1_3

namespace CurvedJ3.AuditSheets36
open CurvedJ3.AuditGap CurvedJ3.AuditPort
set_option maxRecDepth 65536
set_option maxHeartbeats 3000000
theorem c1_3Ap0 : readPod true none 2 ([5,0,4],[0,0,0,0,0,0,0,2]) = [[5,0,4,7,7]] := by decide +kernel
theorem c1_3Ap1 : readPod true none 2 ([5,0,7],[0,0,0,0,1,0,0,1]) = [[5,0,7,4,7],[5,0,7,7,4]] := by decide +kernel
theorem c1_3Ap2 : readPod true none 2 ([5,4,0],[0,0,0,0,0,0,0,2]) = [[5,4,0,7,7]] := by decide +kernel
theorem c1_3Ap3 : readPod true none 2 ([5,4,7],[1,0,0,0,0,0,0,1]) = [[5,4,7,0,7]] := by decide +kernel
theorem c1_3Ap4 : readPod true none 2 ([5,7,0],[0,0,0,0,1,0,0,1]) = [[5,7,0,4,7]] := by decide +kernel
theorem c1_3Ap5 : readPod true none 2 ([5,7,4],[1,0,0,0,0,0,0,1]) = [] := by decide +kernel
theorem c1_3Ap6 : readPod true none 2 ([5,7,7],[1,0,0,0,1,0,0,0]) = [] := by decide +kernel
theorem c1_3Ap7 : readPod true none 2 ([7,0,4],[0,0,0,0,0,1,0,1]) = [] := by decide +kernel

end CurvedJ3.AuditSheets36
