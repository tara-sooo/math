import audit.Sheets36.D1_5

namespace CurvedJ3.AuditSheets36
open CurvedJ3.AuditGap CurvedJ3.AuditPort
set_option maxRecDepth 65536
set_option maxHeartbeats 3000000
theorem c1_5Bp8 : readPod false none 3 ([5,3,3],[0,0,0,1,0,1,0,1]) = [] := by decide +kernel
theorem c1_5Bp9 : readPod false none 3 ([5,3,5],[0,0,0,2,0,0,0,1]) = [] := by decide +kernel
theorem c1_5Bp10 : readPod false none 3 ([5,3,7],[0,0,0,2,0,1,0,0]) = [] := by decide +kernel
theorem c1_5Bp11 : readPod false none 3 ([5,5,3],[0,0,0,2,0,0,0,1]) = [] := by decide +kernel
theorem c1_5Bp12 : readPod false none 3 ([5,5,7],[0,0,0,3,0,0,0,0]) = [] := by decide +kernel
theorem c1_5Bp13 : readPod false none 3 ([5,7,3],[0,0,0,2,0,1,0,0]) = [] := by decide +kernel
theorem c1_5Bp14 : readPod false none 3 ([5,7,5],[0,0,0,3,0,0,0,0]) = [] := by decide +kernel
theorem c1_5Bp15 : readPod false none 3 ([7,3,3],[0,0,0,1,0,2,0,0]) = [] := by decide +kernel

end CurvedJ3.AuditSheets36
