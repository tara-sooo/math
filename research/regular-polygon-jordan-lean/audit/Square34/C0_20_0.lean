import audit.GapExclude

namespace CurvedJ3.AuditSheets34
open CurvedJ3.AuditGap CurvedJ3.AuditPort
set_option maxRecDepth 65536
set_option maxHeartbeats 3000000
def c0_20A : List (List Nat) := [[7,0,0,2,7,7],[7,0,0,7,2,7],[7,0,2,0,7,7],[7,0,2,7,0,7],[7,0,2,7,7,0],[7,0,7,0,7,2]]
def c0_20B : List (List Nat) := [[3,4,3,5,6,5],[3,4,5,5,3,6],[3,4,6,5,3,5],[3,5,4,5,3,6]]
def c0_20K : List Nat := [2059,576460752303423489,0,576460752303425546]

theorem c0_20Ap0 : readPod true none 3 ([7,0,0],[0,0,1,0,0,0,0,2]) = [[7,0,0,2,7,7],[7,0,0,7,2,7]] := by decide +kernel
theorem c0_20Ap1 : readPod true none 3 ([7,0,2],[1,0,0,0,0,0,0,2]) = [[7,0,2,0,7,7],[7,0,2,7,0,7],[7,0,2,7,7,0]] := by decide +kernel
theorem c0_20Ap2 : readPod true none 3 ([7,0,7],[1,0,1,0,0,0,0,1]) = [[7,0,7,0,7,2]] := by decide +kernel
theorem c0_20Ap3 : readPod true none 3 ([7,2,0],[1,0,0,0,0,0,0,2]) = [] := by decide +kernel
theorem c0_20Ap4 : readPod true none 3 ([7,2,7],[2,0,0,0,0,0,0,1]) = [] := by decide +kernel
theorem c0_20Ap5 : readPod true none 3 ([7,7,0],[1,0,1,0,0,0,0,1]) = [] := by decide +kernel
theorem c0_20Ap6 : readPod true none 3 ([7,7,2],[2,0,0,0,0,0,0,1]) = [] := by decide +kernel
theorem c0_20Ap7 : readPod true none 3 ([7,7,7],[2,0,1,0,0,0,0,0]) = [] := by decide +kernel

private theorem c0_20Aprefixes : capPods 2 [2,0,1,0,0,0,0,3] = [([7,0,0],[0,0,1,0,0,0,0,2]),([7,0,2],[1,0,0,0,0,0,0,2]),([7,0,7],[1,0,1,0,0,0,0,1]),([7,2,0],[1,0,0,0,0,0,0,2]),([7,2,7],[2,0,0,0,0,0,0,1]),([7,7,0],[1,0,1,0,0,0,0,1]),([7,7,2],[2,0,0,0,0,0,0,1]),([7,7,7],[2,0,1,0,0,0,0,0])] := by decide +kernel
private theorem c0_20AMerge {g : Pod → List (List Nat)} {p : Pod} {ps : List Pod} {w ws : List (List Nat)} (one : g p=w) (rest : ps.flatMap g=ws) : (p::ps).flatMap g=w++ws := by
  rw [List.flatMap_cons,one,rest]
theorem c0_20ACensus : census true [2,0,1,0,0,0,0,3] 2 none = c0_20A := by
  exact (congrArg (fun v : List Pod => v.flatMap (readPod true none 3)) c0_20Aprefixes).trans (c0_20AMerge c0_20Ap0 (c0_20AMerge c0_20Ap1 (c0_20AMerge c0_20Ap2 (c0_20AMerge c0_20Ap3 (c0_20AMerge c0_20Ap4 (c0_20AMerge c0_20Ap5 (c0_20AMerge c0_20Ap6 (c0_20AMerge c0_20Ap7 (rfl : ([] : List Pod).flatMap (readPod true none 3) = [])))))))))
#print axioms c0_20ACensus

theorem c0_20Bp0 : readPod false (some c0_20K) 3 ([3,3,4],[0,0,0,0,0,2,1,0]) = [] := by decide +kernel
theorem c0_20Bp1 : readPod false (some c0_20K) 3 ([3,3,5],[0,0,0,0,1,1,1,0]) = [] := by decide +kernel
theorem c0_20Bp2 : readPod false (some c0_20K) 3 ([3,3,6],[0,0,0,0,1,2,0,0]) = [] := by decide +kernel
theorem c0_20Bp3 : readPod false (some c0_20K) 3 ([3,4,3],[0,0,0,0,0,2,1,0]) = [[3,4,3,5,6,5]] := by decide +kernel
theorem c0_20Bp4 : readPod false (some c0_20K) 3 ([3,4,5],[0,0,0,1,0,1,1,0]) = [[3,4,5,5,3,6]] := by decide +kernel
theorem c0_20Bp5 : readPod false (some c0_20K) 3 ([3,4,6],[0,0,0,1,0,2,0,0]) = [[3,4,6,5,3,5]] := by decide +kernel
theorem c0_20Bp6 : readPod false (some c0_20K) 3 ([3,5,3],[0,0,0,0,1,1,1,0]) = [] := by decide +kernel
theorem c0_20Bp7 : readPod false (some c0_20K) 3 ([3,5,4],[0,0,0,1,0,1,1,0]) = [[3,5,4,5,3,6]] := by decide +kernel

theorem c0_20Bp8 : readPod false (some c0_20K) 3 ([3,5,5],[0,0,0,1,1,0,1,0]) = [] := by decide +kernel
theorem c0_20Bp9 : readPod false (some c0_20K) 3 ([3,5,6],[0,0,0,1,1,1,0,0]) = [] := by decide +kernel
theorem c0_20Bp10 : readPod false (some c0_20K) 3 ([3,6,3],[0,0,0,0,1,2,0,0]) = [] := by decide +kernel
theorem c0_20Bp11 : readPod false (some c0_20K) 3 ([3,6,4],[0,0,0,1,0,2,0,0]) = [] := by decide +kernel
theorem c0_20Bp12 : readPod false (some c0_20K) 3 ([3,6,5],[0,0,0,1,1,1,0,0]) = [] := by decide +kernel
theorem c0_20Bp13 : readPod false (some c0_20K) 3 ([5,3,3],[0,0,0,0,1,1,1,0]) = [] := by decide +kernel
theorem c0_20Bp14 : readPod false (some c0_20K) 3 ([5,3,4],[0,0,0,1,0,1,1,0]) = [] := by decide +kernel
theorem c0_20Bp15 : readPod false (some c0_20K) 3 ([5,3,5],[0,0,0,1,1,0,1,0]) = [] := by decide +kernel

end CurvedJ3.AuditSheets34
