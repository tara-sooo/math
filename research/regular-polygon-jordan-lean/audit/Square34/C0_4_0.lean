import audit.GapExclude

namespace CurvedJ3.AuditSheets34
open CurvedJ3.AuditGap CurvedJ3.AuditPort
set_option maxRecDepth 65536
set_option maxHeartbeats 3000000
def c0_4A : List (List Nat) := [[7,2,7,7]]
def c0_4B : List (List Nat) := [[3,0,3,4,0,5,6,5],[3,0,3,4,6,5,0,5],[3,0,3,5,0,4,6,5],[3,0,4,0,3,5,6,5],[3,0,4,3,0,5,6,5],[3,0,4,3,5,6,5,0],[3,0,4,5,5,0,3,6],[3,0,4,6,5,0,3,5],[3,0,4,6,5,3,0,5],[3,0,4,6,5,3,5,0],[3,0,5,0,3,4,6,5],[3,0,5,3,0,5,6,4],[3,0,5,3,4,6,5,0],[3,0,5,4,5,0,3,6],[3,0,5,6,5,0,3,4],[3,0,6,0,3,4,5,5],[3,0,6,0,3,5,4,5],[3,4,0,5,0,5,3,6],[3,4,0,6,0,5,3,5],[3,4,3,5,0,6,0,5],[3,5,0,4,0,5,3,6]]
def c0_4K : List Nat := [0]

theorem c0_4Ap0 : readPod true none 1 ([7,2,7],[0,0,0,0,0,0,0,1]) = [[7,2,7,7]] := by decide +kernel
theorem c0_4Ap1 : readPod true none 1 ([7,7,2],[0,0,0,0,0,0,0,1]) = [] := by decide +kernel
theorem c0_4Ap2 : readPod true none 1 ([7,7,7],[0,0,1,0,0,0,0,0]) = [] := by decide +kernel

private theorem c0_4Aprefixes : capPods 2 [0,0,1,0,0,0,0,3] = [([7,2,7],[0,0,0,0,0,0,0,1]),([7,7,2],[0,0,0,0,0,0,0,1]),([7,7,7],[0,0,1,0,0,0,0,0])] := by decide +kernel
private theorem c0_4AMerge {g : Pod → List (List Nat)} {p : Pod} {ps : List Pod} {w ws : List (List Nat)} (one : g p=w) (rest : ps.flatMap g=ws) : (p::ps).flatMap g=w++ws := by
  rw [List.flatMap_cons,one,rest]
theorem c0_4ACensus : census true [0,0,1,0,0,0,0,3] 2 none = c0_4A := by
  exact (congrArg (fun v : List Pod => v.flatMap (readPod true none 1)) c0_4Aprefixes).trans (c0_4AMerge c0_4Ap0 (c0_4AMerge c0_4Ap1 (c0_4AMerge c0_4Ap2 (rfl : ([] : List Pod).flatMap (readPod true none 1) = []))))
#print axioms c0_4ACensus

theorem c0_4Bp0 : readPod false (some c0_4K) 4 ([3,0,0,3],[0,0,0,0,1,2,1,0]) = [] := by decide +kernel
theorem c0_4Bp1 : readPod false (some c0_4K) 4 ([3,0,0,4],[0,0,0,1,0,2,1,0]) = [] := by decide +kernel
theorem c0_4Bp2 : readPod false (some c0_4K) 4 ([3,0,0,5],[0,0,0,1,1,1,1,0]) = [] := by decide +kernel

theorem c0_4Bp3 : readPod false (some c0_4K) 4 ([3,0,0,6],[0,0,0,1,1,2,0,0]) = [] := by decide +kernel
theorem c0_4Bp4 : readPod false (some c0_4K) 4 ([3,0,3,0],[0,0,0,0,1,2,1,0]) = [] := by decide +kernel
theorem c0_4Bp5 : readPod false (some c0_4K) 4 ([3,0,3,4],[1,0,0,0,0,2,1,0]) = [[3,0,3,4,0,5,6,5],[3,0,3,4,6,5,0,5]] := by decide +kernel

theorem c0_4Bp6 : readPod false (some c0_4K) 4 ([3,0,3,5],[1,0,0,0,1,1,1,0]) = [[3,0,3,5,0,4,6,5]] := by decide +kernel
theorem c0_4Bp7 : readPod false (some c0_4K) 4 ([3,0,3,6],[1,0,0,0,1,2,0,0]) = [] := by decide +kernel
theorem c0_4Bp8 : readPod false (some c0_4K) 4 ([3,0,4,0],[0,0,0,1,0,2,1,0]) = [[3,0,4,0,3,5,6,5]] := by decide +kernel

end CurvedJ3.AuditSheets34
