import audit.GapExclude

namespace CurvedJ3.AuditSheets34
open CurvedJ3.AuditGap CurvedJ3.AuditPort
set_option maxRecDepth 65536
set_option maxHeartbeats 3000000
def c0_22A : List (List Nat) := [[7,0,7,0,7,2,4]]
def c0_22B : List (List Nat) := [[3,3,5,5,6],[3,3,5,6,5],[3,5,3,5,6],[3,5,5,3,6]]
def c0_22K : List Nat := [790016,512,527360,262144]

theorem c0_22Ap0 : readPod true (some c0_22K) 4 ([7,0,0],[0,0,1,0,1,0,0,2]) = [] := by decide +kernel
theorem c0_22Ap1 : readPod true (some c0_22K) 4 ([7,0,2],[1,0,0,0,1,0,0,2]) = [] := by decide +kernel
theorem c0_22Ap2 : readPod true (some c0_22K) 4 ([7,0,4],[1,0,1,0,0,0,0,2]) = [] := by decide +kernel

theorem c0_22Ap3 : readPod true (some c0_22K) 4 ([7,0,7],[1,0,1,0,1,0,0,1]) = [[7,0,7,0,7,2,4]] := by decide +kernel
theorem c0_22Ap4 : readPod true (some c0_22K) 4 ([7,2,0],[1,0,0,0,1,0,0,2]) = [] := by decide +kernel
theorem c0_22Ap5 : readPod true (some c0_22K) 4 ([7,2,4],[2,0,0,0,0,0,0,2]) = [] := by decide +kernel
theorem c0_22Ap6 : readPod true (some c0_22K) 4 ([7,2,7],[2,0,0,0,1,0,0,1]) = [] := by decide +kernel

theorem c0_22Ap7 : readPod true (some c0_22K) 4 ([7,4,0],[1,0,1,0,0,0,0,2]) = [] := by decide +kernel
theorem c0_22Ap8 : readPod true (some c0_22K) 4 ([7,4,2],[2,0,0,0,0,0,0,2]) = [] := by decide +kernel
theorem c0_22Ap9 : readPod true (some c0_22K) 4 ([7,4,7],[2,0,1,0,0,0,0,1]) = [] := by decide +kernel
theorem c0_22Ap10 : readPod true (some c0_22K) 4 ([7,7,0],[1,0,1,0,1,0,0,1]) = [] := by decide +kernel

end CurvedJ3.AuditSheets34
