import audit.GapExclude

namespace CurvedJ3.AuditSheets34
open CurvedJ3.AuditGap CurvedJ3.AuditPort
set_option maxRecDepth 65536
set_option maxHeartbeats 3000000
def c3_2A : List (List Nat) := [[5,2,5,5]]
def c3_2B : List (List Nat) := [[1,0,1,3,4,3],[1,0,3,4,3,1],[1,3,0,3,1,4],[1,3,0,4,1,3]]
def c3_2K : List Nat := [0]

theorem c3_2Ap0 : readPod true none 1 ([5,2,5],[0,0,0,0,0,1]) = [[5,2,5,5]] := by decide +kernel
theorem c3_2Ap1 : readPod true none 1 ([5,5,2],[0,0,0,0,0,1]) = [] := by decide +kernel
theorem c3_2Ap2 : readPod true none 1 ([5,5,5],[0,0,1,0,0,0]) = [] := by decide +kernel

private theorem c3_2Aprefixes : capPods 2 [0,0,1,0,0,3] = [([5,2,5],[0,0,0,0,0,1]),([5,5,2],[0,0,0,0,0,1]),([5,5,5],[0,0,1,0,0,0])] := by decide +kernel
private theorem c3_2AMerge {g : Pod → List (List Nat)} {p : Pod} {ps : List Pod} {w ws : List (List Nat)} (one : g p=w) (rest : ps.flatMap g=ws) : (p::ps).flatMap g=w++ws := by
  rw [List.flatMap_cons,one,rest]
theorem c3_2ACensus : census true [0,0,1,0,0,3] 2 none = c3_2A := by
  exact (congrArg (fun v : List Pod => v.flatMap (readPod true none 1)) c3_2Aprefixes).trans (c3_2AMerge c3_2Ap0 (c3_2AMerge c3_2Ap1 (c3_2AMerge c3_2Ap2 (rfl : ([] : List Pod).flatMap (readPod true none 1) = []))))
#print axioms c3_2ACensus

theorem c3_2Bp0 : readPod false (some c3_2K) 3 ([1,0,1],[0,0,0,2,1,0]) = [[1,0,1,3,4,3]] := by decide +kernel
theorem c3_2Bp1 : readPod false (some c3_2K) 3 ([1,0,3],[0,1,0,1,1,0]) = [[1,0,3,4,3,1]] := by decide +kernel
theorem c3_2Bp2 : readPod false (some c3_2K) 3 ([1,0,4],[0,1,0,2,0,0]) = [] := by decide +kernel
theorem c3_2Bp3 : readPod false (some c3_2K) 3 ([1,1,0],[0,0,0,2,1,0]) = [] := by decide +kernel
theorem c3_2Bp4 : readPod false (some c3_2K) 3 ([1,1,3],[1,0,0,1,1,0]) = [] := by decide +kernel
theorem c3_2Bp5 : readPod false (some c3_2K) 3 ([1,1,4],[1,0,0,2,0,0]) = [] := by decide +kernel
theorem c3_2Bp6 : readPod false (some c3_2K) 3 ([1,3,0],[0,1,0,1,1,0]) = [[1,3,0,3,1,4],[1,3,0,4,1,3]] := by decide +kernel
theorem c3_2Bp7 : readPod false (some c3_2K) 3 ([1,3,1],[1,0,0,1,1,0]) = [] := by decide +kernel

theorem c3_2Bp8 : readPod false (some c3_2K) 3 ([1,3,3],[1,1,0,0,1,0]) = [] := by decide +kernel
theorem c3_2Bp9 : readPod false (some c3_2K) 3 ([1,3,4],[1,1,0,1,0,0]) = [] := by decide +kernel
theorem c3_2Bp10 : readPod false (some c3_2K) 3 ([1,4,0],[0,1,0,2,0,0]) = [] := by decide +kernel
theorem c3_2Bp11 : readPod false (some c3_2K) 3 ([1,4,1],[1,0,0,2,0,0]) = [] := by decide +kernel
theorem c3_2Bp12 : readPod false (some c3_2K) 3 ([1,4,3],[1,1,0,1,0,0]) = [] := by decide +kernel
theorem c3_2Bp13 : readPod false (some c3_2K) 3 ([3,0,1],[0,1,0,1,1,0]) = [] := by decide +kernel
theorem c3_2Bp14 : readPod false (some c3_2K) 3 ([3,0,3],[0,2,0,0,1,0]) = [] := by decide +kernel
theorem c3_2Bp15 : readPod false (some c3_2K) 3 ([3,0,4],[0,2,0,1,0,0]) = [] := by decide +kernel

theorem c3_2Bp16 : readPod false (some c3_2K) 3 ([3,1,0],[0,1,0,1,1,0]) = [] := by decide +kernel
theorem c3_2Bp17 : readPod false (some c3_2K) 3 ([3,1,1],[1,0,0,1,1,0]) = [] := by decide +kernel
theorem c3_2Bp18 : readPod false (some c3_2K) 3 ([3,1,3],[1,1,0,0,1,0]) = [] := by decide +kernel
theorem c3_2Bp19 : readPod false (some c3_2K) 3 ([3,1,4],[1,1,0,1,0,0]) = [] := by decide +kernel
theorem c3_2Bp20 : readPod false (some c3_2K) 3 ([3,3,0],[0,2,0,0,1,0]) = [] := by decide +kernel
theorem c3_2Bp21 : readPod false (some c3_2K) 3 ([3,3,1],[1,1,0,0,1,0]) = [] := by decide +kernel
theorem c3_2Bp22 : readPod false (some c3_2K) 3 ([3,3,4],[1,2,0,0,0,0]) = [] := by decide +kernel
theorem c3_2Bp23 : readPod false (some c3_2K) 3 ([3,4,0],[0,2,0,1,0,0]) = [] := by decide +kernel

theorem c3_2Bp24 : readPod false (some c3_2K) 3 ([3,4,1],[1,1,0,1,0,0]) = [] := by decide +kernel
theorem c3_2Bp25 : readPod false (some c3_2K) 3 ([3,4,3],[1,2,0,0,0,0]) = [] := by decide +kernel

end CurvedJ3.AuditSheets34
