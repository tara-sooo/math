import audit.GapExclude

namespace CurvedJ3.AuditSheets34
open CurvedJ3.AuditGap CurvedJ3.AuditPort
set_option maxRecDepth 65536
set_option maxHeartbeats 3000000
def c4_4A : List (List Nat) := [[5,0,5,5]]
def c4_4B : List (List Nat) := [[1,2,1,3,4,3],[1,2,3,3,1,4],[1,2,4,3,1,3],[1,3,2,3,1,4]]
def c4_4K : List Nat := [0]

theorem c4_4Ap0 : readPod true none 1 ([5,0,5],[0,0,0,0,0,1]) = [[5,0,5,5]] := by decide +kernel
theorem c4_4Ap1 : readPod true none 1 ([5,5,0],[0,0,0,0,0,1]) = [] := by decide +kernel
theorem c4_4Ap2 : readPod true none 1 ([5,5,5],[1,0,0,0,0,0]) = [] := by decide +kernel

private theorem c4_4Aprefixes : capPods 2 [1,0,0,0,0,3] = [([5,0,5],[0,0,0,0,0,1]),([5,5,0],[0,0,0,0,0,1]),([5,5,5],[1,0,0,0,0,0])] := by decide +kernel
private theorem c4_4AMerge {g : Pod → List (List Nat)} {p : Pod} {ps : List Pod} {w ws : List (List Nat)} (one : g p=w) (rest : ps.flatMap g=ws) : (p::ps).flatMap g=w++ws := by
  rw [List.flatMap_cons,one,rest]
theorem c4_4ACensus : census true [1,0,0,0,0,3] 2 none = c4_4A := by
  exact (congrArg (fun v : List Pod => v.flatMap (readPod true none 1)) c4_4Aprefixes).trans (c4_4AMerge c4_4Ap0 (c4_4AMerge c4_4Ap1 (c4_4AMerge c4_4Ap2 (rfl : ([] : List Pod).flatMap (readPod true none 1) = []))))
#print axioms c4_4ACensus

theorem c4_4Bp0 : readPod false (some c4_4K) 3 ([1,1,2],[0,0,0,2,1,0]) = [] := by decide +kernel
theorem c4_4Bp1 : readPod false (some c4_4K) 3 ([1,1,3],[0,0,1,1,1,0]) = [] := by decide +kernel
theorem c4_4Bp2 : readPod false (some c4_4K) 3 ([1,1,4],[0,0,1,2,0,0]) = [] := by decide +kernel
theorem c4_4Bp3 : readPod false (some c4_4K) 3 ([1,2,1],[0,0,0,2,1,0]) = [[1,2,1,3,4,3]] := by decide +kernel
theorem c4_4Bp4 : readPod false (some c4_4K) 3 ([1,2,3],[0,1,0,1,1,0]) = [[1,2,3,3,1,4]] := by decide +kernel
theorem c4_4Bp5 : readPod false (some c4_4K) 3 ([1,2,4],[0,1,0,2,0,0]) = [[1,2,4,3,1,3]] := by decide +kernel
theorem c4_4Bp6 : readPod false (some c4_4K) 3 ([1,3,1],[0,0,1,1,1,0]) = [] := by decide +kernel
theorem c4_4Bp7 : readPod false (some c4_4K) 3 ([1,3,2],[0,1,0,1,1,0]) = [[1,3,2,3,1,4]] := by decide +kernel

theorem c4_4Bp8 : readPod false (some c4_4K) 3 ([1,3,3],[0,1,1,0,1,0]) = [] := by decide +kernel
theorem c4_4Bp9 : readPod false (some c4_4K) 3 ([1,3,4],[0,1,1,1,0,0]) = [] := by decide +kernel
theorem c4_4Bp10 : readPod false (some c4_4K) 3 ([1,4,1],[0,0,1,2,0,0]) = [] := by decide +kernel
theorem c4_4Bp11 : readPod false (some c4_4K) 3 ([1,4,2],[0,1,0,2,0,0]) = [] := by decide +kernel
theorem c4_4Bp12 : readPod false (some c4_4K) 3 ([1,4,3],[0,1,1,1,0,0]) = [] := by decide +kernel
theorem c4_4Bp13 : readPod false (some c4_4K) 3 ([3,1,1],[0,0,1,1,1,0]) = [] := by decide +kernel
theorem c4_4Bp14 : readPod false (some c4_4K) 3 ([3,1,2],[0,1,0,1,1,0]) = [] := by decide +kernel
theorem c4_4Bp15 : readPod false (some c4_4K) 3 ([3,1,3],[0,1,1,0,1,0]) = [] := by decide +kernel

theorem c4_4Bp16 : readPod false (some c4_4K) 3 ([3,1,4],[0,1,1,1,0,0]) = [] := by decide +kernel
theorem c4_4Bp17 : readPod false (some c4_4K) 3 ([3,2,1],[0,1,0,1,1,0]) = [] := by decide +kernel
theorem c4_4Bp18 : readPod false (some c4_4K) 3 ([3,2,3],[0,2,0,0,1,0]) = [] := by decide +kernel
theorem c4_4Bp19 : readPod false (some c4_4K) 3 ([3,2,4],[0,2,0,1,0,0]) = [] := by decide +kernel
theorem c4_4Bp20 : readPod false (some c4_4K) 3 ([3,3,1],[0,1,1,0,1,0]) = [] := by decide +kernel
theorem c4_4Bp21 : readPod false (some c4_4K) 3 ([3,3,2],[0,2,0,0,1,0]) = [] := by decide +kernel
theorem c4_4Bp22 : readPod false (some c4_4K) 3 ([3,3,4],[0,2,1,0,0,0]) = [] := by decide +kernel
theorem c4_4Bp23 : readPod false (some c4_4K) 3 ([3,4,1],[0,1,1,1,0,0]) = [] := by decide +kernel

theorem c4_4Bp24 : readPod false (some c4_4K) 3 ([3,4,2],[0,2,0,1,0,0]) = [] := by decide +kernel
theorem c4_4Bp25 : readPod false (some c4_4K) 3 ([3,4,3],[0,2,1,0,0,0]) = [] := by decide +kernel

end CurvedJ3.AuditSheets34
