import audit.GapExclude

namespace CurvedJ3.AuditSheets34
open CurvedJ3.AuditGap CurvedJ3.AuditPort
set_option maxRecDepth 65536
set_option maxHeartbeats 3000000
def c1_1A : List (List Nat) := [[5,2,5,5]]
def c1_1B : List (List Nat) := [[3,0,3,5,0,5],[3,0,5,0,3,5],[3,0,5,3,0,5],[3,0,5,3,5,0]]
def c1_1K : List Nat := [0]

theorem c1_1Ap0 : readPod true none 1 ([5,2,5],[0,0,0,0,0,1]) = [[5,2,5,5]] := by decide +kernel
theorem c1_1Ap1 : readPod true none 1 ([5,5,2],[0,0,0,0,0,1]) = [] := by decide +kernel
theorem c1_1Ap2 : readPod true none 1 ([5,5,5],[0,0,1,0,0,0]) = [] := by decide +kernel

private theorem c1_1Aprefixes : capPods 2 [0,0,1,0,0,3] = [([5,2,5],[0,0,0,0,0,1]),([5,5,2],[0,0,0,0,0,1]),([5,5,5],[0,0,1,0,0,0])] := by decide +kernel
private theorem c1_1AMerge {g : Pod → List (List Nat)} {p : Pod} {ps : List Pod} {w ws : List (List Nat)} (one : g p=w) (rest : ps.flatMap g=ws) : (p::ps).flatMap g=w++ws := by
  rw [List.flatMap_cons,one,rest]
theorem c1_1ACensus : census true [0,0,1,0,0,3] 2 none = c1_1A := by
  exact (congrArg (fun v : List Pod => v.flatMap (readPod true none 1)) c1_1Aprefixes).trans (c1_1AMerge c1_1Ap0 (c1_1AMerge c1_1Ap1 (c1_1AMerge c1_1Ap2 (rfl : ([] : List Pod).flatMap (readPod true none 1) = []))))
#print axioms c1_1ACensus

theorem c1_1Bp0 : readPod false (some c1_1K) 3 ([3,0,0],[0,0,0,1,0,2]) = [] := by decide +kernel
theorem c1_1Bp1 : readPod false (some c1_1K) 3 ([3,0,3],[1,0,0,0,0,2]) = [[3,0,3,5,0,5]] := by decide +kernel
theorem c1_1Bp2 : readPod false (some c1_1K) 3 ([3,0,5],[1,0,0,1,0,1]) = [[3,0,5,0,3,5],[3,0,5,3,0,5],[3,0,5,3,5,0]] := by decide +kernel
theorem c1_1Bp3 : readPod false (some c1_1K) 3 ([3,3,0],[1,0,0,0,0,2]) = [] := by decide +kernel
theorem c1_1Bp4 : readPod false (some c1_1K) 3 ([3,3,5],[2,0,0,0,0,1]) = [] := by decide +kernel
theorem c1_1Bp5 : readPod false (some c1_1K) 3 ([3,5,0],[1,0,0,1,0,1]) = [] := by decide +kernel
theorem c1_1Bp6 : readPod false (some c1_1K) 3 ([3,5,3],[2,0,0,0,0,1]) = [] := by decide +kernel
theorem c1_1Bp7 : readPod false (some c1_1K) 3 ([3,5,5],[2,0,0,1,0,0]) = [] := by decide +kernel

theorem c1_1Bp8 : readPod false (some c1_1K) 3 ([5,0,0],[0,0,0,2,0,1]) = [] := by decide +kernel
theorem c1_1Bp9 : readPod false (some c1_1K) 3 ([5,0,3],[1,0,0,1,0,1]) = [] := by decide +kernel
theorem c1_1Bp10 : readPod false (some c1_1K) 3 ([5,0,5],[1,0,0,2,0,0]) = [] := by decide +kernel
theorem c1_1Bp11 : readPod false (some c1_1K) 3 ([5,3,0],[1,0,0,1,0,1]) = [] := by decide +kernel
theorem c1_1Bp12 : readPod false (some c1_1K) 3 ([5,3,3],[2,0,0,0,0,1]) = [] := by decide +kernel
theorem c1_1Bp13 : readPod false (some c1_1K) 3 ([5,3,5],[2,0,0,1,0,0]) = [] := by decide +kernel
theorem c1_1Bp14 : readPod false (some c1_1K) 3 ([5,5,0],[1,0,0,2,0,0]) = [] := by decide +kernel
theorem c1_1Bp15 : readPod false (some c1_1K) 3 ([5,5,3],[2,0,0,1,0,0]) = [] := by decide +kernel

private theorem c1_1Bprefixes : capPods 2 [2,0,0,2,0,2] = [([3,0,0],[0,0,0,1,0,2]),([3,0,3],[1,0,0,0,0,2]),([3,0,5],[1,0,0,1,0,1]),([3,3,0],[1,0,0,0,0,2]),([3,3,5],[2,0,0,0,0,1]),([3,5,0],[1,0,0,1,0,1]),([3,5,3],[2,0,0,0,0,1]),([3,5,5],[2,0,0,1,0,0]),([5,0,0],[0,0,0,2,0,1]),([5,0,3],[1,0,0,1,0,1]),([5,0,5],[1,0,0,2,0,0]),([5,3,0],[1,0,0,1,0,1]),([5,3,3],[2,0,0,0,0,1]),([5,3,5],[2,0,0,1,0,0]),([5,5,0],[1,0,0,2,0,0]),([5,5,3],[2,0,0,1,0,0])] := by decide +kernel
private theorem c1_1BMerge {g : Pod → List (List Nat)} {p : Pod} {ps : List Pod} {w ws : List (List Nat)} (one : g p=w) (rest : ps.flatMap g=ws) : (p::ps).flatMap g=w++ws := by
  rw [List.flatMap_cons,one,rest]
theorem c1_1BCensus : census false [2,0,0,2,0,2] 2 (some c1_1K) = c1_1B := by
  exact (congrArg (fun v : List Pod => v.flatMap (readPod false (some c1_1K) 3)) c1_1Bprefixes).trans (c1_1BMerge c1_1Bp0 (c1_1BMerge c1_1Bp1 (c1_1BMerge c1_1Bp2 (c1_1BMerge c1_1Bp3 (c1_1BMerge c1_1Bp4 (c1_1BMerge c1_1Bp5 (c1_1BMerge c1_1Bp6 (c1_1BMerge c1_1Bp7 (c1_1BMerge c1_1Bp8 (c1_1BMerge c1_1Bp9 (c1_1BMerge c1_1Bp10 (c1_1BMerge c1_1Bp11 (c1_1BMerge c1_1Bp12 (c1_1BMerge c1_1Bp13 (c1_1BMerge c1_1Bp14 (c1_1BMerge c1_1Bp15 (rfl : ([] : List Pod).flatMap (readPod false (some c1_1K) 3) = [])))))))))))))))))
#print axioms c1_1BCensus

private theorem c1_1L0 : strongLayout 3 (table34[1]!) [⟨0,2,true⟩,⟨1,2,false⟩,⟨3,2,false⟩] [5,2,5,5] [3,0,3,5,0,5] = ⟨3,4,10,#[2,1,2,2,1,0,1,2,0,2],#[1,2,3,0,5,6,7,8,9,4],#[1,1,2,3,4,4,5,6,6,7],#[10,10,50,50,1,1,10,2,2,10],#[2,3,5],#[true,false,false],false⟩ := by rfl
theorem c1_1reject0 : joinedTest 3 (table34[1]!) [⟨0,2,true⟩,⟨1,2,false⟩,⟨3,2,false⟩] [5,2,5,5] [3,0,3,5,0,5] = false := by
  unfold joinedTest
  rw [c1_1L0]
  all_goals decide +kernel
#print axioms c1_1reject0

end CurvedJ3.AuditSheets34
