import audit.GapExclude

namespace CurvedJ3.AuditSheets34
open CurvedJ3.AuditGap CurvedJ3.AuditPort
set_option maxRecDepth 65536
set_option maxHeartbeats 3000000
def c0_14A : List (List Nat) := [[7,0,2,4,7,7],[7,0,2,7,4,7],[7,0,2,7,7,4],[7,0,4,2,7,7],[7,0,4,7,2,7],[7,0,4,7,7,2],[7,0,7,2,4,7],[7,0,7,2,7,4],[7,0,7,4,2,7],[7,2,0,4,7,7]]
def c0_14B : List (List Nat) := [[3,0,3,5,6,5],[3,0,5,3,5,6],[3,0,5,3,6,5],[3,0,5,6,3,5],[3,0,6,5,3,5],[3,5,0,5,3,6],[3,5,0,6,3,5]]
def c0_14K : List Nat := [525322,576460752303425546,3084,576460752303947788,576460752303950848,0,526342]

theorem c0_14Ap0 : readPod true none 3 ([7,0,2],[0,0,0,0,1,0,0,2]) = [[7,0,2,4,7,7],[7,0,2,7,4,7],[7,0,2,7,7,4]] := by decide +kernel
theorem c0_14Ap1 : readPod true none 3 ([7,0,4],[0,0,1,0,0,0,0,2]) = [[7,0,4,2,7,7],[7,0,4,7,2,7],[7,0,4,7,7,2]] := by decide +kernel
theorem c0_14Ap2 : readPod true none 3 ([7,0,7],[0,0,1,0,1,0,0,1]) = [[7,0,7,2,4,7],[7,0,7,2,7,4],[7,0,7,4,2,7]] := by decide +kernel
theorem c0_14Ap3 : readPod true none 3 ([7,2,0],[0,0,0,0,1,0,0,2]) = [[7,2,0,4,7,7]] := by decide +kernel
theorem c0_14Ap4 : readPod true none 3 ([7,2,4],[1,0,0,0,0,0,0,2]) = [] := by decide +kernel
theorem c0_14Ap5 : readPod true none 3 ([7,2,7],[1,0,0,0,1,0,0,1]) = [] := by decide +kernel
theorem c0_14Ap6 : readPod true none 3 ([7,4,0],[0,0,1,0,0,0,0,2]) = [] := by decide +kernel
theorem c0_14Ap7 : readPod true none 3 ([7,4,2],[1,0,0,0,0,0,0,2]) = [] := by decide +kernel

theorem c0_14Ap8 : readPod true none 3 ([7,4,7],[1,0,1,0,0,0,0,1]) = [] := by decide +kernel
theorem c0_14Ap9 : readPod true none 3 ([7,7,0],[0,0,1,0,1,0,0,1]) = [] := by decide +kernel
theorem c0_14Ap10 : readPod true none 3 ([7,7,2],[1,0,0,0,1,0,0,1]) = [] := by decide +kernel
theorem c0_14Ap11 : readPod true none 3 ([7,7,4],[1,0,1,0,0,0,0,1]) = [] := by decide +kernel
theorem c0_14Ap12 : readPod true none 3 ([7,7,7],[1,0,1,0,1,0,0,0]) = [] := by decide +kernel

private theorem c0_14Aprefixes : capPods 2 [1,0,1,0,1,0,0,3] = [([7,0,2],[0,0,0,0,1,0,0,2]),([7,0,4],[0,0,1,0,0,0,0,2]),([7,0,7],[0,0,1,0,1,0,0,1]),([7,2,0],[0,0,0,0,1,0,0,2]),([7,2,4],[1,0,0,0,0,0,0,2]),([7,2,7],[1,0,0,0,1,0,0,1]),([7,4,0],[0,0,1,0,0,0,0,2]),([7,4,2],[1,0,0,0,0,0,0,2]),([7,4,7],[1,0,1,0,0,0,0,1]),([7,7,0],[0,0,1,0,1,0,0,1]),([7,7,2],[1,0,0,0,1,0,0,1]),([7,7,4],[1,0,1,0,0,0,0,1]),([7,7,7],[1,0,1,0,1,0,0,0])] := by decide +kernel
private theorem c0_14AMerge {g : Pod → List (List Nat)} {p : Pod} {ps : List Pod} {w ws : List (List Nat)} (one : g p=w) (rest : ps.flatMap g=ws) : (p::ps).flatMap g=w++ws := by
  rw [List.flatMap_cons,one,rest]
theorem c0_14ACensus : census true [1,0,1,0,1,0,0,3] 2 none = c0_14A := by
  exact (congrArg (fun v : List Pod => v.flatMap (readPod true none 3)) c0_14Aprefixes).trans (c0_14AMerge c0_14Ap0 (c0_14AMerge c0_14Ap1 (c0_14AMerge c0_14Ap2 (c0_14AMerge c0_14Ap3 (c0_14AMerge c0_14Ap4 (c0_14AMerge c0_14Ap5 (c0_14AMerge c0_14Ap6 (c0_14AMerge c0_14Ap7 (c0_14AMerge c0_14Ap8 (c0_14AMerge c0_14Ap9 (c0_14AMerge c0_14Ap10 (c0_14AMerge c0_14Ap11 (c0_14AMerge c0_14Ap12 (rfl : ([] : List Pod).flatMap (readPod true none 3) = []))))))))))))))
#print axioms c0_14ACensus

theorem c0_14Bp0 : readPod false (some c0_14K) 3 ([3,0,3],[0,0,0,0,0,2,1,0]) = [[3,0,3,5,6,5]] := by decide +kernel
theorem c0_14Bp1 : readPod false (some c0_14K) 3 ([3,0,5],[0,0,0,1,0,1,1,0]) = [[3,0,5,3,5,6],[3,0,5,3,6,5],[3,0,5,6,3,5]] := by decide +kernel
theorem c0_14Bp2 : readPod false (some c0_14K) 3 ([3,0,6],[0,0,0,1,0,2,0,0]) = [[3,0,6,5,3,5]] := by decide +kernel
theorem c0_14Bp3 : readPod false (some c0_14K) 3 ([3,3,0],[0,0,0,0,0,2,1,0]) = [] := by decide +kernel
theorem c0_14Bp4 : readPod false (some c0_14K) 3 ([3,3,5],[1,0,0,0,0,1,1,0]) = [] := by decide +kernel
theorem c0_14Bp5 : readPod false (some c0_14K) 3 ([3,3,6],[1,0,0,0,0,2,0,0]) = [] := by decide +kernel
theorem c0_14Bp6 : readPod false (some c0_14K) 3 ([3,5,0],[0,0,0,1,0,1,1,0]) = [[3,5,0,5,3,6],[3,5,0,6,3,5]] := by decide +kernel
theorem c0_14Bp7 : readPod false (some c0_14K) 3 ([3,5,3],[1,0,0,0,0,1,1,0]) = [] := by decide +kernel

end CurvedJ3.AuditSheets34
