import audit.GapExclude

namespace CurvedJ3.AuditSheets34
open CurvedJ3.AuditGap CurvedJ3.AuditPort
set_option maxRecDepth 65536
set_option maxHeartbeats 3000000
def c1_2A : List (List Nat) := [[5,0,5,5]]
def c1_2B : List (List Nat) := [[3,0,2,5,3,5],[3,0,3,5,2,5],[3,2,3,5,0,5],[3,2,5,0,5,3]]
def c1_2K : List Nat := [0]

theorem c1_2Ap0 : readPod true none 1 ([5,0,5],[0,0,0,0,0,1]) = [[5,0,5,5]] := by decide +kernel
theorem c1_2Ap1 : readPod true none 1 ([5,5,0],[0,0,0,0,0,1]) = [] := by decide +kernel
theorem c1_2Ap2 : readPod true none 1 ([5,5,5],[1,0,0,0,0,0]) = [] := by decide +kernel

private theorem c1_2Aprefixes : capPods 2 [1,0,0,0,0,3] = [([5,0,5],[0,0,0,0,0,1]),([5,5,0],[0,0,0,0,0,1]),([5,5,5],[1,0,0,0,0,0])] := by decide +kernel
private theorem c1_2AMerge {g : Pod → List (List Nat)} {p : Pod} {ps : List Pod} {w ws : List (List Nat)} (one : g p=w) (rest : ps.flatMap g=ws) : (p::ps).flatMap g=w++ws := by
  rw [List.flatMap_cons,one,rest]
theorem c1_2ACensus : census true [1,0,0,0,0,3] 2 none = c1_2A := by
  exact (congrArg (fun v : List Pod => v.flatMap (readPod true none 1)) c1_2Aprefixes).trans (c1_2AMerge c1_2Ap0 (c1_2AMerge c1_2Ap1 (c1_2AMerge c1_2Ap2 (rfl : ([] : List Pod).flatMap (readPod true none 1) = []))))
#print axioms c1_2ACensus

theorem c1_2Bp0 : readPod false (some c1_2K) 3 ([3,0,2],[0,0,0,1,0,2]) = [[3,0,2,5,3,5]] := by decide +kernel
theorem c1_2Bp1 : readPod false (some c1_2K) 3 ([3,0,3],[0,0,1,0,0,2]) = [[3,0,3,5,2,5]] := by decide +kernel
theorem c1_2Bp2 : readPod false (some c1_2K) 3 ([3,0,5],[0,0,1,1,0,1]) = [] := by decide +kernel
theorem c1_2Bp3 : readPod false (some c1_2K) 3 ([3,2,0],[0,0,0,1,0,2]) = [] := by decide +kernel
theorem c1_2Bp4 : readPod false (some c1_2K) 3 ([3,2,3],[1,0,0,0,0,2]) = [[3,2,3,5,0,5]] := by decide +kernel
theorem c1_2Bp5 : readPod false (some c1_2K) 3 ([3,2,5],[1,0,0,1,0,1]) = [[3,2,5,0,5,3]] := by decide +kernel
theorem c1_2Bp6 : readPod false (some c1_2K) 3 ([3,3,0],[0,0,1,0,0,2]) = [] := by decide +kernel
theorem c1_2Bp7 : readPod false (some c1_2K) 3 ([3,3,2],[1,0,0,0,0,2]) = [] := by decide +kernel

theorem c1_2Bp8 : readPod false (some c1_2K) 3 ([3,3,5],[1,0,1,0,0,1]) = [] := by decide +kernel
theorem c1_2Bp9 : readPod false (some c1_2K) 3 ([3,5,0],[0,0,1,1,0,1]) = [] := by decide +kernel
theorem c1_2Bp10 : readPod false (some c1_2K) 3 ([3,5,2],[1,0,0,1,0,1]) = [] := by decide +kernel
theorem c1_2Bp11 : readPod false (some c1_2K) 3 ([3,5,3],[1,0,1,0,0,1]) = [] := by decide +kernel
theorem c1_2Bp12 : readPod false (some c1_2K) 3 ([3,5,5],[1,0,1,1,0,0]) = [] := by decide +kernel
theorem c1_2Bp13 : readPod false (some c1_2K) 3 ([5,0,2],[0,0,0,2,0,1]) = [] := by decide +kernel
theorem c1_2Bp14 : readPod false (some c1_2K) 3 ([5,0,3],[0,0,1,1,0,1]) = [] := by decide +kernel
theorem c1_2Bp15 : readPod false (some c1_2K) 3 ([5,0,5],[0,0,1,2,0,0]) = [] := by decide +kernel

theorem c1_2Bp16 : readPod false (some c1_2K) 3 ([5,2,0],[0,0,0,2,0,1]) = [] := by decide +kernel
theorem c1_2Bp17 : readPod false (some c1_2K) 3 ([5,2,3],[1,0,0,1,0,1]) = [] := by decide +kernel
theorem c1_2Bp18 : readPod false (some c1_2K) 3 ([5,2,5],[1,0,0,2,0,0]) = [] := by decide +kernel
theorem c1_2Bp19 : readPod false (some c1_2K) 3 ([5,3,0],[0,0,1,1,0,1]) = [] := by decide +kernel
theorem c1_2Bp20 : readPod false (some c1_2K) 3 ([5,3,2],[1,0,0,1,0,1]) = [] := by decide +kernel
theorem c1_2Bp21 : readPod false (some c1_2K) 3 ([5,3,3],[1,0,1,0,0,1]) = [] := by decide +kernel
theorem c1_2Bp22 : readPod false (some c1_2K) 3 ([5,3,5],[1,0,1,1,0,0]) = [] := by decide +kernel
theorem c1_2Bp23 : readPod false (some c1_2K) 3 ([5,5,0],[0,0,1,2,0,0]) = [] := by decide +kernel

theorem c1_2Bp24 : readPod false (some c1_2K) 3 ([5,5,2],[1,0,0,2,0,0]) = [] := by decide +kernel
theorem c1_2Bp25 : readPod false (some c1_2K) 3 ([5,5,3],[1,0,1,1,0,0]) = [] := by decide +kernel

end CurvedJ3.AuditSheets34
