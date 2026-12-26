import audit.Sheets36.D1_3

namespace CurvedJ3.AuditSheets36
open CurvedJ3.AuditGap CurvedJ3.AuditPort
set_option maxRecDepth 65536
set_option maxHeartbeats 3000000
theorem c1_3Ap16 : readPod true none 2 ([7,7,0],[0,0,0,0,1,1,0,0]) = [] := by decide +kernel
theorem c1_3Ap17 : readPod true none 2 ([7,7,4],[1,0,0,0,0,1,0,0]) = [] := by decide +kernel
theorem c1_3Ap18 : readPod true none 2 ([7,7,5],[1,0,0,0,1,0,0,0]) = [] := by decide +kernel

end CurvedJ3.AuditSheets36
