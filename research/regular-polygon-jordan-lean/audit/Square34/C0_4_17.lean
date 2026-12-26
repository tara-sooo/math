import audit.Square34.C0_4_16

namespace CurvedJ3.AuditSheets34
open CurvedJ3.AuditGap CurvedJ3.AuditPort
set_option maxRecDepth 65536
set_option maxHeartbeats 3000000
theorem c0_4Bp158 : readPod false (some c0_4K) 4 ([5,6,3,0],[1,0,0,1,1,1,0,0]) = [] := by decide +kernel
theorem c0_4Bp159 : readPod false (some c0_4K) 4 ([5,6,3,3],[2,0,0,0,1,1,0,0]) = [] := by decide +kernel
theorem c0_4Bp160 : readPod false (some c0_4K) 4 ([5,6,3,4],[2,0,0,1,0,1,0,0]) = [] := by decide +kernel

theorem c0_4Bp161 : readPod false (some c0_4K) 4 ([5,6,3,5],[2,0,0,1,1,0,0,0]) = [] := by decide +kernel
theorem c0_4Bp162 : readPod false (some c0_4K) 4 ([5,6,4,0],[1,0,0,2,0,1,0,0]) = [] := by decide +kernel
theorem c0_4Bp163 : readPod false (some c0_4K) 4 ([5,6,4,3],[2,0,0,1,0,1,0,0]) = [] := by decide +kernel
theorem c0_4Bp164 : readPod false (some c0_4K) 4 ([5,6,4,5],[2,0,0,2,0,0,0,0]) = [] := by decide +kernel
theorem c0_4Bp165 : readPod false (some c0_4K) 4 ([5,6,5,0],[1,0,0,2,1,0,0,0]) = [] := by decide +kernel

theorem c0_4Bp166 : readPod false (some c0_4K) 4 ([5,6,5,3],[2,0,0,1,1,0,0,0]) = [] := by decide +kernel
theorem c0_4Bp167 : readPod false (some c0_4K) 4 ([5,6,5,4],[2,0,0,2,0,0,0,0]) = [] := by decide +kernel

end CurvedJ3.AuditSheets34
