import audit.GapExclude

namespace CurvedJ3.AuditSheets34
open CurvedJ3.AuditGap CurvedJ3.AuditPort
set_option maxRecDepth 65536
set_option maxHeartbeats 3000000
def c3_6A : List (List Nat) := [[5,0,2,5,5],[5,0,5,2,5]]
def c3_6B : List (List Nat) := [[1,3,1,3,4]]
def c3_6K : List Nat := [1030,1125899906842624]

theorem c3_6Ap0 : readPod true none 2 ([5,0,2],[0,0,0,0,0,2]) = [[5,0,2,5,5]] := by decide +kernel
theorem c3_6Ap1 : readPod true none 2 ([5,0,5],[0,0,1,0,0,1]) = [[5,0,5,2,5]] := by decide +kernel
theorem c3_6Ap2 : readPod true none 2 ([5,2,0],[0,0,0,0,0,2]) = [] := by decide +kernel
theorem c3_6Ap3 : readPod true none 2 ([5,2,5],[1,0,0,0,0,1]) = [] := by decide +kernel
theorem c3_6Ap4 : readPod true none 2 ([5,5,0],[0,0,1,0,0,1]) = [] := by decide +kernel
theorem c3_6Ap5 : readPod true none 2 ([5,5,2],[1,0,0,0,0,1]) = [] := by decide +kernel
theorem c3_6Ap6 : readPod true none 2 ([5,5,5],[1,0,1,0,0,0]) = [] := by decide +kernel

private theorem c3_6Aprefixes : capPods 2 [1,0,1,0,0,3] = [([5,0,2],[0,0,0,0,0,2]),([5,0,5],[0,0,1,0,0,1]),([5,2,0],[0,0,0,0,0,2]),([5,2,5],[1,0,0,0,0,1]),([5,5,0],[0,0,1,0,0,1]),([5,5,2],[1,0,0,0,0,1]),([5,5,5],[1,0,1,0,0,0])] := by decide +kernel
private theorem c3_6AMerge {g : Pod → List (List Nat)} {p : Pod} {ps : List Pod} {w ws : List (List Nat)} (one : g p=w) (rest : ps.flatMap g=ws) : (p::ps).flatMap g=w++ws := by
  rw [List.flatMap_cons,one,rest]
theorem c3_6ACensus : census true [1,0,1,0,0,3] 2 none = c3_6A := by
  exact (congrArg (fun v : List Pod => v.flatMap (readPod true none 2)) c3_6Aprefixes).trans (c3_6AMerge c3_6Ap0 (c3_6AMerge c3_6Ap1 (c3_6AMerge c3_6Ap2 (c3_6AMerge c3_6Ap3 (c3_6AMerge c3_6Ap4 (c3_6AMerge c3_6Ap5 (c3_6AMerge c3_6Ap6 (rfl : ([] : List Pod).flatMap (readPod true none 2) = []))))))))
#print axioms c3_6ACensus

theorem c3_6Bp0 : readPod false (some c3_6K) 2 ([1,1,3],[0,0,0,1,1,0]) = [] := by decide +kernel
theorem c3_6Bp1 : readPod false (some c3_6K) 2 ([1,1,4],[0,0,0,2,0,0]) = [] := by decide +kernel
theorem c3_6Bp2 : readPod false (some c3_6K) 2 ([1,3,1],[0,0,0,1,1,0]) = [[1,3,1,3,4]] := by decide +kernel
theorem c3_6Bp3 : readPod false (some c3_6K) 2 ([1,3,3],[0,1,0,0,1,0]) = [] := by decide +kernel
theorem c3_6Bp4 : readPod false (some c3_6K) 2 ([1,3,4],[0,1,0,1,0,0]) = [] := by decide +kernel
theorem c3_6Bp5 : readPod false (some c3_6K) 2 ([1,4,1],[0,0,0,2,0,0]) = [] := by decide +kernel
theorem c3_6Bp6 : readPod false (some c3_6K) 2 ([1,4,3],[0,1,0,1,0,0]) = [] := by decide +kernel
theorem c3_6Bp7 : readPod false (some c3_6K) 2 ([3,1,1],[0,0,0,1,1,0]) = [] := by decide +kernel

theorem c3_6Bp8 : readPod false (some c3_6K) 2 ([3,1,3],[0,1,0,0,1,0]) = [] := by decide +kernel
theorem c3_6Bp9 : readPod false (some c3_6K) 2 ([3,1,4],[0,1,0,1,0,0]) = [] := by decide +kernel
theorem c3_6Bp10 : readPod false (some c3_6K) 2 ([3,3,1],[0,1,0,0,1,0]) = [] := by decide +kernel
theorem c3_6Bp11 : readPod false (some c3_6K) 2 ([3,3,4],[0,2,0,0,0,0]) = [] := by decide +kernel
theorem c3_6Bp12 : readPod false (some c3_6K) 2 ([3,4,1],[0,1,0,1,0,0]) = [] := by decide +kernel
theorem c3_6Bp13 : readPod false (some c3_6K) 2 ([3,4,3],[0,2,0,0,0,0]) = [] := by decide +kernel

private theorem c3_6Bprefixes : capPods 2 [0,2,0,2,1,0] = [([1,1,3],[0,0,0,1,1,0]),([1,1,4],[0,0,0,2,0,0]),([1,3,1],[0,0,0,1,1,0]),([1,3,3],[0,1,0,0,1,0]),([1,3,4],[0,1,0,1,0,0]),([1,4,1],[0,0,0,2,0,0]),([1,4,3],[0,1,0,1,0,0]),([3,1,1],[0,0,0,1,1,0]),([3,1,3],[0,1,0,0,1,0]),([3,1,4],[0,1,0,1,0,0]),([3,3,1],[0,1,0,0,1,0]),([3,3,4],[0,2,0,0,0,0]),([3,4,1],[0,1,0,1,0,0]),([3,4,3],[0,2,0,0,0,0])] := by decide +kernel
private theorem c3_6BMerge {g : Pod → List (List Nat)} {p : Pod} {ps : List Pod} {w ws : List (List Nat)} (one : g p=w) (rest : ps.flatMap g=ws) : (p::ps).flatMap g=w++ws := by
  rw [List.flatMap_cons,one,rest]
theorem c3_6BCensus : census false [0,2,0,2,1,0] 2 (some c3_6K) = c3_6B := by
  exact (congrArg (fun v : List Pod => v.flatMap (readPod false (some c3_6K) 2)) c3_6Bprefixes).trans (c3_6BMerge c3_6Bp0 (c3_6BMerge c3_6Bp1 (c3_6BMerge c3_6Bp2 (c3_6BMerge c3_6Bp3 (c3_6BMerge c3_6Bp4 (c3_6BMerge c3_6Bp5 (c3_6BMerge c3_6Bp6 (c3_6BMerge c3_6Bp7 (c3_6BMerge c3_6Bp8 (c3_6BMerge c3_6Bp9 (c3_6BMerge c3_6Bp10 (c3_6BMerge c3_6Bp11 (c3_6BMerge c3_6Bp12 (c3_6BMerge c3_6Bp13 (rfl : ([] : List Pod).flatMap (readPod false (some c3_6K) 2) = [])))))))))))))))
#print axioms c3_6BCensus

private theorem c3_6L0 : strongLayout 3 (table34[3]!) [⟨1,2,false⟩,⟨1,2,false⟩,⟨3,1,true⟩] [5,0,2,5,5] [1,3,1,3,4] = ⟨3,5,10,#[2,0,1,2,2,0,1,0,1,2],#[1,2,3,4,0,6,7,8,9,5],#[1,1,1,2,3,4,5,6,7,7],#[2,1,10,50,50,1,1,1,10,2],#[3,3,4],#[false,false,true],true⟩ := by rfl
theorem c3_6reject0 : joinedTest 3 (table34[3]!) [⟨1,2,false⟩,⟨1,2,false⟩,⟨3,1,true⟩] [5,0,2,5,5] [1,3,1,3,4] = false := by
  unfold joinedTest
  rw [c3_6L0]
  all_goals decide +kernel
#print axioms c3_6reject0

end CurvedJ3.AuditSheets34
