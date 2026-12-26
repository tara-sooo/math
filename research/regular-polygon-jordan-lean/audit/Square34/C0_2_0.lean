import audit.GapExclude

namespace CurvedJ3.AuditSheets34
open CurvedJ3.AuditGap CurvedJ3.AuditPort
set_option maxRecDepth 65536
set_option maxHeartbeats 3000000
def c0_2A : List (List Nat) := [[7,4,7,7]]
def c0_2B : List (List Nat) := [[3,0,2,0,3,5,6,5],[3,0,2,5,0,5,3,6],[3,0,2,5,6,5,3,0],[3,0,2,6,3,5,0,5],[3,0,3,5,0,5,2,6],[3,0,5,0,2,5,3,6],[3,0,5,0,2,6,3,5],[3,0,5,0,3,5,2,6],[3,0,5,2,0,5,3,6],[3,0,5,2,5,0,3,6],[3,0,5,2,6,3,0,5],[3,0,5,2,6,3,5,0],[3,0,5,3,5,0,2,6],[3,0,5,3,6,2,0,5],[3,0,5,6,5,0,2,3],[3,0,5,6,5,0,3,2],[3,0,6,0,2,5,3,5],[3,0,6,0,3,5,2,5],[3,2,3,5,0,6,0,5],[3,2,5,0,6,0,5,3],[3,5,0,2,0,5,3,6]]
def c0_2K : List Nat := [0]

theorem c0_2Ap0 : readPod true none 1 ([7,4,7],[0,0,0,0,0,0,0,1]) = [[7,4,7,7]] := by decide +kernel
theorem c0_2Ap1 : readPod true none 1 ([7,7,4],[0,0,0,0,0,0,0,1]) = [] := by decide +kernel
theorem c0_2Ap2 : readPod true none 1 ([7,7,7],[0,0,0,0,1,0,0,0]) = [] := by decide +kernel

private theorem c0_2Aprefixes : capPods 2 [0,0,0,0,1,0,0,3] = [([7,4,7],[0,0,0,0,0,0,0,1]),([7,7,4],[0,0,0,0,0,0,0,1]),([7,7,7],[0,0,0,0,1,0,0,0])] := by decide +kernel
private theorem c0_2AMerge {g : Pod → List (List Nat)} {p : Pod} {ps : List Pod} {w ws : List (List Nat)} (one : g p=w) (rest : ps.flatMap g=ws) : (p::ps).flatMap g=w++ws := by
  rw [List.flatMap_cons,one,rest]
theorem c0_2ACensus : census true [0,0,0,0,1,0,0,3] 2 none = c0_2A := by
  exact (congrArg (fun v : List Pod => v.flatMap (readPod true none 1)) c0_2Aprefixes).trans (c0_2AMerge c0_2Ap0 (c0_2AMerge c0_2Ap1 (c0_2AMerge c0_2Ap2 (rfl : ([] : List Pod).flatMap (readPod true none 1) = []))))
#print axioms c0_2ACensus

theorem c0_2Bp0 : readPod false (some c0_2K) 4 ([3,0,0,2],[0,0,0,1,0,2,1,0]) = [] := by decide +kernel
theorem c0_2Bp1 : readPod false (some c0_2K) 4 ([3,0,0,3],[0,0,1,0,0,2,1,0]) = [] := by decide +kernel
theorem c0_2Bp2 : readPod false (some c0_2K) 4 ([3,0,0,5],[0,0,1,1,0,1,1,0]) = [] := by decide +kernel

theorem c0_2Bp3 : readPod false (some c0_2K) 4 ([3,0,0,6],[0,0,1,1,0,2,0,0]) = [] := by decide +kernel
theorem c0_2Bp4 : readPod false (some c0_2K) 4 ([3,0,2,0],[0,0,0,1,0,2,1,0]) = [[3,0,2,0,3,5,6,5]] := by decide +kernel
theorem c0_2Bp5 : readPod false (some c0_2K) 4 ([3,0,2,3],[1,0,0,0,0,2,1,0]) = [] := by decide +kernel

theorem c0_2Bp6 : readPod false (some c0_2K) 4 ([3,0,2,5],[1,0,0,1,0,1,1,0]) = [[3,0,2,5,0,5,3,6],[3,0,2,5,6,5,3,0]] := by decide +kernel
theorem c0_2Bp7 : readPod false (some c0_2K) 4 ([3,0,2,6],[1,0,0,1,0,2,0,0]) = [[3,0,2,6,3,5,0,5]] := by decide +kernel
theorem c0_2Bp8 : readPod false (some c0_2K) 4 ([3,0,3,0],[0,0,1,0,0,2,1,0]) = [] := by decide +kernel

end CurvedJ3.AuditSheets34
