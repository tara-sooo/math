import audit.GapExclude

namespace CurvedJ3.AuditSheets34
open CurvedJ3.AuditGap CurvedJ3.AuditPort
set_option maxRecDepth 65536
set_option maxHeartbeats 3000000
def c0_12A : List (List Nat) := [[7,0,2,7,7],[7,0,7,2,7]]
def c0_12B : List (List Nat) := [[3,0,6,3,4,5,5],[3,0,6,3,5,4,5],[3,0,6,3,5,5,4]]
def c0_12K : List Nat := [2058,576460752303423488]

theorem c0_12Ap0 : readPod true none 2 ([7,0,2],[0,0,0,0,0,0,0,2]) = [[7,0,2,7,7]] := by decide +kernel
theorem c0_12Ap1 : readPod true none 2 ([7,0,7],[0,0,1,0,0,0,0,1]) = [[7,0,7,2,7]] := by decide +kernel
theorem c0_12Ap2 : readPod true none 2 ([7,2,0],[0,0,0,0,0,0,0,2]) = [] := by decide +kernel
theorem c0_12Ap3 : readPod true none 2 ([7,2,7],[1,0,0,0,0,0,0,1]) = [] := by decide +kernel
theorem c0_12Ap4 : readPod true none 2 ([7,7,0],[0,0,1,0,0,0,0,1]) = [] := by decide +kernel
theorem c0_12Ap5 : readPod true none 2 ([7,7,2],[1,0,0,0,0,0,0,1]) = [] := by decide +kernel
theorem c0_12Ap6 : readPod true none 2 ([7,7,7],[1,0,1,0,0,0,0,0]) = [] := by decide +kernel

private theorem c0_12Aprefixes : capPods 2 [1,0,1,0,0,0,0,3] = [([7,0,2],[0,0,0,0,0,0,0,2]),([7,0,7],[0,0,1,0,0,0,0,1]),([7,2,0],[0,0,0,0,0,0,0,2]),([7,2,7],[1,0,0,0,0,0,0,1]),([7,7,0],[0,0,1,0,0,0,0,1]),([7,7,2],[1,0,0,0,0,0,0,1]),([7,7,7],[1,0,1,0,0,0,0,0])] := by decide +kernel
private theorem c0_12AMerge {g : Pod → List (List Nat)} {p : Pod} {ps : List Pod} {w ws : List (List Nat)} (one : g p=w) (rest : ps.flatMap g=ws) : (p::ps).flatMap g=w++ws := by
  rw [List.flatMap_cons,one,rest]
theorem c0_12ACensus : census true [1,0,1,0,0,0,0,3] 2 none = c0_12A := by
  exact (congrArg (fun v : List Pod => v.flatMap (readPod true none 2)) c0_12Aprefixes).trans (c0_12AMerge c0_12Ap0 (c0_12AMerge c0_12Ap1 (c0_12AMerge c0_12Ap2 (c0_12AMerge c0_12Ap3 (c0_12AMerge c0_12Ap4 (c0_12AMerge c0_12Ap5 (c0_12AMerge c0_12Ap6 (rfl : ([] : List Pod).flatMap (readPod true none 2) = []))))))))
#print axioms c0_12ACensus

theorem c0_12Bp0 : readPod false (some c0_12K) 4 ([3,0,3],[0,0,0,0,1,2,1,0]) = [] := by decide +kernel
theorem c0_12Bp1 : readPod false (some c0_12K) 4 ([3,0,4],[0,0,0,1,0,2,1,0]) = [] := by decide +kernel
theorem c0_12Bp2 : readPod false (some c0_12K) 4 ([3,0,5],[0,0,0,1,1,1,1,0]) = [] := by decide +kernel

theorem c0_12Bp3 : readPod false (some c0_12K) 4 ([3,0,6],[0,0,0,1,1,2,0,0]) = [[3,0,6,3,4,5,5],[3,0,6,3,5,4,5],[3,0,6,3,5,5,4]] := by decide +kernel
theorem c0_12Bp4 : readPod false (some c0_12K) 4 ([3,3,0],[0,0,0,0,1,2,1,0]) = [] := by decide +kernel
theorem c0_12Bp5 : readPod false (some c0_12K) 4 ([3,3,4],[1,0,0,0,0,2,1,0]) = [] := by decide +kernel

end CurvedJ3.AuditSheets34
