import audit.Sheets36.D1_5

namespace CurvedJ3.AuditSheets36
open CurvedJ3.AuditGap CurvedJ3.AuditPort
set_option maxRecDepth 65536
set_option maxHeartbeats 3000000
theorem c1_5Bp16 : readPod false none 3 ([7,3,5],[0,0,0,2,0,1,0,0]) = [] := by decide +kernel
theorem c1_5Bp17 : readPod false none 3 ([7,5,3],[0,0,0,2,0,1,0,0]) = [] := by decide +kernel
theorem c1_5Bp18 : readPod false none 3 ([7,5,5],[0,0,0,3,0,0,0,0]) = [] := by decide +kernel

end CurvedJ3.AuditSheets36
