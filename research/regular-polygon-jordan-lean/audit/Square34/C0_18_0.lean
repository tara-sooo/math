import audit.GapExclude

namespace CurvedJ3.AuditSheets34
open CurvedJ3.AuditGap CurvedJ3.AuditPort
set_option maxRecDepth 65536
set_option maxHeartbeats 3000000
def c0_18A : List (List Nat) := [[7,0,0,4,7,7],[7,0,0,7,4,7],[7,0,4,0,7,7],[7,0,4,7,0,7],[7,0,4,7,7,0],[7,0,7,0,7,4]]
def c0_18B : List (List Nat) := [[3,2,3,5,6,5],[3,2,5,6,5,3],[3,5,2,5,3,6],[3,5,2,6,3,5]]
def c0_18K : List Nat := [524301,576460752303423489,0,576460752303947788]

theorem c0_18Ap0 : readPod true none 3 ([7,0,0],[0,0,0,0,1,0,0,2]) = [[7,0,0,4,7,7],[7,0,0,7,4,7]] := by decide +kernel
theorem c0_18Ap1 : readPod true none 3 ([7,0,4],[1,0,0,0,0,0,0,2]) = [[7,0,4,0,7,7],[7,0,4,7,0,7],[7,0,4,7,7,0]] := by decide +kernel
theorem c0_18Ap2 : readPod true none 3 ([7,0,7],[1,0,0,0,1,0,0,1]) = [[7,0,7,0,7,4]] := by decide +kernel
theorem c0_18Ap3 : readPod true none 3 ([7,4,0],[1,0,0,0,0,0,0,2]) = [] := by decide +kernel
theorem c0_18Ap4 : readPod true none 3 ([7,4,7],[2,0,0,0,0,0,0,1]) = [] := by decide +kernel
theorem c0_18Ap5 : readPod true none 3 ([7,7,0],[1,0,0,0,1,0,0,1]) = [] := by decide +kernel
theorem c0_18Ap6 : readPod true none 3 ([7,7,4],[2,0,0,0,0,0,0,1]) = [] := by decide +kernel
theorem c0_18Ap7 : readPod true none 3 ([7,7,7],[2,0,0,0,1,0,0,0]) = [] := by decide +kernel

private theorem c0_18Aprefixes : capPods 2 [2,0,0,0,1,0,0,3] = [([7,0,0],[0,0,0,0,1,0,0,2]),([7,0,4],[1,0,0,0,0,0,0,2]),([7,0,7],[1,0,0,0,1,0,0,1]),([7,4,0],[1,0,0,0,0,0,0,2]),([7,4,7],[2,0,0,0,0,0,0,1]),([7,7,0],[1,0,0,0,1,0,0,1]),([7,7,4],[2,0,0,0,0,0,0,1]),([7,7,7],[2,0,0,0,1,0,0,0])] := by decide +kernel
private theorem c0_18AMerge {g : Pod → List (List Nat)} {p : Pod} {ps : List Pod} {w ws : List (List Nat)} (one : g p=w) (rest : ps.flatMap g=ws) : (p::ps).flatMap g=w++ws := by
  rw [List.flatMap_cons,one,rest]
theorem c0_18ACensus : census true [2,0,0,0,1,0,0,3] 2 none = c0_18A := by
  exact (congrArg (fun v : List Pod => v.flatMap (readPod true none 3)) c0_18Aprefixes).trans (c0_18AMerge c0_18Ap0 (c0_18AMerge c0_18Ap1 (c0_18AMerge c0_18Ap2 (c0_18AMerge c0_18Ap3 (c0_18AMerge c0_18Ap4 (c0_18AMerge c0_18Ap5 (c0_18AMerge c0_18Ap6 (c0_18AMerge c0_18Ap7 (rfl : ([] : List Pod).flatMap (readPod true none 3) = [])))))))))
#print axioms c0_18ACensus

theorem c0_18Bp0 : readPod false (some c0_18K) 3 ([3,2,3],[0,0,0,0,0,2,1,0]) = [[3,2,3,5,6,5]] := by decide +kernel
theorem c0_18Bp1 : readPod false (some c0_18K) 3 ([3,2,5],[0,0,0,1,0,1,1,0]) = [[3,2,5,6,5,3]] := by decide +kernel
theorem c0_18Bp2 : readPod false (some c0_18K) 3 ([3,2,6],[0,0,0,1,0,2,0,0]) = [] := by decide +kernel
theorem c0_18Bp3 : readPod false (some c0_18K) 3 ([3,3,2],[0,0,0,0,0,2,1,0]) = [] := by decide +kernel
theorem c0_18Bp4 : readPod false (some c0_18K) 3 ([3,3,5],[0,0,1,0,0,1,1,0]) = [] := by decide +kernel
theorem c0_18Bp5 : readPod false (some c0_18K) 3 ([3,3,6],[0,0,1,0,0,2,0,0]) = [] := by decide +kernel
theorem c0_18Bp6 : readPod false (some c0_18K) 3 ([3,5,2],[0,0,0,1,0,1,1,0]) = [[3,5,2,5,3,6],[3,5,2,6,3,5]] := by decide +kernel
theorem c0_18Bp7 : readPod false (some c0_18K) 3 ([3,5,3],[0,0,1,0,0,1,1,0]) = [] := by decide +kernel

theorem c0_18Bp8 : readPod false (some c0_18K) 3 ([3,5,5],[0,0,1,1,0,0,1,0]) = [] := by decide +kernel
theorem c0_18Bp9 : readPod false (some c0_18K) 3 ([3,5,6],[0,0,1,1,0,1,0,0]) = [] := by decide +kernel
theorem c0_18Bp10 : readPod false (some c0_18K) 3 ([3,6,2],[0,0,0,1,0,2,0,0]) = [] := by decide +kernel
theorem c0_18Bp11 : readPod false (some c0_18K) 3 ([3,6,3],[0,0,1,0,0,2,0,0]) = [] := by decide +kernel
theorem c0_18Bp12 : readPod false (some c0_18K) 3 ([3,6,5],[0,0,1,1,0,1,0,0]) = [] := by decide +kernel
theorem c0_18Bp13 : readPod false (some c0_18K) 3 ([5,2,3],[0,0,0,1,0,1,1,0]) = [] := by decide +kernel
theorem c0_18Bp14 : readPod false (some c0_18K) 3 ([5,2,5],[0,0,0,2,0,0,1,0]) = [] := by decide +kernel
theorem c0_18Bp15 : readPod false (some c0_18K) 3 ([5,2,6],[0,0,0,2,0,1,0,0]) = [] := by decide +kernel

end CurvedJ3.AuditSheets34
