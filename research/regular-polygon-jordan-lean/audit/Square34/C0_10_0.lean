import audit.GapExclude

namespace CurvedJ3.AuditSheets34
open CurvedJ3.AuditGap CurvedJ3.AuditPort
set_option maxRecDepth 65536
set_option maxHeartbeats 3000000
def c0_10A : List (List Nat) := [[7,0,4,7,7],[7,0,7,4,7]]
def c0_10B : List (List Nat) := [[3,2,3,5,0,6,5],[3,2,5,0,6,5,3],[3,2,5,6,0,5,3]]
def c0_10K : List Nat := [524300,576460752303423488]

theorem c0_10Ap0 : readPod true none 2 ([7,0,4],[0,0,0,0,0,0,0,2]) = [[7,0,4,7,7]] := by decide +kernel
theorem c0_10Ap1 : readPod true none 2 ([7,0,7],[0,0,0,0,1,0,0,1]) = [[7,0,7,4,7]] := by decide +kernel
theorem c0_10Ap2 : readPod true none 2 ([7,4,0],[0,0,0,0,0,0,0,2]) = [] := by decide +kernel
theorem c0_10Ap3 : readPod true none 2 ([7,4,7],[1,0,0,0,0,0,0,1]) = [] := by decide +kernel
theorem c0_10Ap4 : readPod true none 2 ([7,7,0],[0,0,0,0,1,0,0,1]) = [] := by decide +kernel
theorem c0_10Ap5 : readPod true none 2 ([7,7,4],[1,0,0,0,0,0,0,1]) = [] := by decide +kernel
theorem c0_10Ap6 : readPod true none 2 ([7,7,7],[1,0,0,0,1,0,0,0]) = [] := by decide +kernel

private theorem c0_10Aprefixes : capPods 2 [1,0,0,0,1,0,0,3] = [([7,0,4],[0,0,0,0,0,0,0,2]),([7,0,7],[0,0,0,0,1,0,0,1]),([7,4,0],[0,0,0,0,0,0,0,2]),([7,4,7],[1,0,0,0,0,0,0,1]),([7,7,0],[0,0,0,0,1,0,0,1]),([7,7,4],[1,0,0,0,0,0,0,1]),([7,7,7],[1,0,0,0,1,0,0,0])] := by decide +kernel
private theorem c0_10AMerge {g : Pod → List (List Nat)} {p : Pod} {ps : List Pod} {w ws : List (List Nat)} (one : g p=w) (rest : ps.flatMap g=ws) : (p::ps).flatMap g=w++ws := by
  rw [List.flatMap_cons,one,rest]
theorem c0_10ACensus : census true [1,0,0,0,1,0,0,3] 2 none = c0_10A := by
  exact (congrArg (fun v : List Pod => v.flatMap (readPod true none 2)) c0_10Aprefixes).trans (c0_10AMerge c0_10Ap0 (c0_10AMerge c0_10Ap1 (c0_10AMerge c0_10Ap2 (c0_10AMerge c0_10Ap3 (c0_10AMerge c0_10Ap4 (c0_10AMerge c0_10Ap5 (c0_10AMerge c0_10Ap6 (rfl : ([] : List Pod).flatMap (readPod true none 2) = []))))))))
#print axioms c0_10ACensus

theorem c0_10Bp0 : readPod false (some c0_10K) 4 ([3,0,2],[0,0,0,1,0,2,1,0]) = [] := by decide +kernel
theorem c0_10Bp1 : readPod false (some c0_10K) 4 ([3,0,3],[0,0,1,0,0,2,1,0]) = [] := by decide +kernel
theorem c0_10Bp2 : readPod false (some c0_10K) 4 ([3,0,5],[0,0,1,1,0,1,1,0]) = [] := by decide +kernel

theorem c0_10Bp3 : readPod false (some c0_10K) 4 ([3,0,6],[0,0,1,1,0,2,0,0]) = [] := by decide +kernel
theorem c0_10Bp4 : readPod false (some c0_10K) 4 ([3,2,0],[0,0,0,1,0,2,1,0]) = [] := by decide +kernel
theorem c0_10Bp5 : readPod false (some c0_10K) 4 ([3,2,3],[1,0,0,0,0,2,1,0]) = [[3,2,3,5,0,6,5]] := by decide +kernel

end CurvedJ3.AuditSheets34
