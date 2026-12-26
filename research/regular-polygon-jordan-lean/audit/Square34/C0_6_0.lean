import audit.GapExclude

namespace CurvedJ3.AuditSheets34
open CurvedJ3.AuditGap CurvedJ3.AuditPort
set_option maxRecDepth 65536
set_option maxHeartbeats 3000000
def c0_6A : List (List Nat) := [[7,2,4,7,7],[7,2,7,4,7]]
def c0_6B : List (List Nat) := [[3,0,3,5,0,5,6],[3,0,5,0,3,5,6],[3,0,5,3,0,5,6],[3,0,5,3,6,5,0]]
def c0_6K : List Nat := [527360,576460752303423488]

theorem c0_6Ap0 : readPod true none 2 ([7,2,4],[0,0,0,0,0,0,0,2]) = [[7,2,4,7,7]] := by decide +kernel
theorem c0_6Ap1 : readPod true none 2 ([7,2,7],[0,0,0,0,1,0,0,1]) = [[7,2,7,4,7]] := by decide +kernel
theorem c0_6Ap2 : readPod true none 2 ([7,4,2],[0,0,0,0,0,0,0,2]) = [] := by decide +kernel
theorem c0_6Ap3 : readPod true none 2 ([7,4,7],[0,0,1,0,0,0,0,1]) = [] := by decide +kernel
theorem c0_6Ap4 : readPod true none 2 ([7,7,2],[0,0,0,0,1,0,0,1]) = [] := by decide +kernel
theorem c0_6Ap5 : readPod true none 2 ([7,7,4],[0,0,1,0,0,0,0,1]) = [] := by decide +kernel
theorem c0_6Ap6 : readPod true none 2 ([7,7,7],[0,0,1,0,1,0,0,0]) = [] := by decide +kernel

private theorem c0_6Aprefixes : capPods 2 [0,0,1,0,1,0,0,3] = [([7,2,4],[0,0,0,0,0,0,0,2]),([7,2,7],[0,0,0,0,1,0,0,1]),([7,4,2],[0,0,0,0,0,0,0,2]),([7,4,7],[0,0,1,0,0,0,0,1]),([7,7,2],[0,0,0,0,1,0,0,1]),([7,7,4],[0,0,1,0,0,0,0,1]),([7,7,7],[0,0,1,0,1,0,0,0])] := by decide +kernel
private theorem c0_6AMerge {g : Pod → List (List Nat)} {p : Pod} {ps : List Pod} {w ws : List (List Nat)} (one : g p=w) (rest : ps.flatMap g=ws) : (p::ps).flatMap g=w++ws := by
  rw [List.flatMap_cons,one,rest]
theorem c0_6ACensus : census true [0,0,1,0,1,0,0,3] 2 none = c0_6A := by
  exact (congrArg (fun v : List Pod => v.flatMap (readPod true none 2)) c0_6Aprefixes).trans (c0_6AMerge c0_6Ap0 (c0_6AMerge c0_6Ap1 (c0_6AMerge c0_6Ap2 (c0_6AMerge c0_6Ap3 (c0_6AMerge c0_6Ap4 (c0_6AMerge c0_6Ap5 (c0_6AMerge c0_6Ap6 (rfl : ([] : List Pod).flatMap (readPod true none 2) = []))))))))
#print axioms c0_6ACensus

theorem c0_6Bp0 : readPod false (some c0_6K) 4 ([3,0,0],[0,0,0,1,0,2,1,0]) = [] := by decide +kernel
theorem c0_6Bp1 : readPod false (some c0_6K) 4 ([3,0,3],[1,0,0,0,0,2,1,0]) = [[3,0,3,5,0,5,6]] := by decide +kernel
theorem c0_6Bp2 : readPod false (some c0_6K) 4 ([3,0,5],[1,0,0,1,0,1,1,0]) = [[3,0,5,0,3,5,6],[3,0,5,3,0,5,6],[3,0,5,3,6,5,0]] := by decide +kernel

theorem c0_6Bp3 : readPod false (some c0_6K) 4 ([3,0,6],[1,0,0,1,0,2,0,0]) = [] := by decide +kernel
theorem c0_6Bp4 : readPod false (some c0_6K) 4 ([3,3,0],[1,0,0,0,0,2,1,0]) = [] := by decide +kernel
theorem c0_6Bp5 : readPod false (some c0_6K) 4 ([3,3,5],[2,0,0,0,0,1,1,0]) = [] := by decide +kernel
theorem c0_6Bp6 : readPod false (some c0_6K) 4 ([3,3,6],[2,0,0,0,0,2,0,0]) = [] := by decide +kernel

end CurvedJ3.AuditSheets34
