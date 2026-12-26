import audit.GapExclude

namespace CurvedJ3.AuditSheets34
open CurvedJ3.AuditGap CurvedJ3.AuditPort
set_option maxRecDepth 65536
set_option maxHeartbeats 3000000
def c1_3A : List (List Nat) := [[5,0,2,5,5],[5,0,5,2,5]]
def c1_3B : List (List Nat) := [[3,0,5,3,5]]
def c1_3K : List Nat := [1030,1125899906842624]

theorem c1_3Ap0 : readPod true none 2 ([5,0,2],[0,0,0,0,0,2]) = [[5,0,2,5,5]] := by decide +kernel
theorem c1_3Ap1 : readPod true none 2 ([5,0,5],[0,0,1,0,0,1]) = [[5,0,5,2,5]] := by decide +kernel
theorem c1_3Ap2 : readPod true none 2 ([5,2,0],[0,0,0,0,0,2]) = [] := by decide +kernel
theorem c1_3Ap3 : readPod true none 2 ([5,2,5],[1,0,0,0,0,1]) = [] := by decide +kernel
theorem c1_3Ap4 : readPod true none 2 ([5,5,0],[0,0,1,0,0,1]) = [] := by decide +kernel
theorem c1_3Ap5 : readPod true none 2 ([5,5,2],[1,0,0,0,0,1]) = [] := by decide +kernel
theorem c1_3Ap6 : readPod true none 2 ([5,5,5],[1,0,1,0,0,0]) = [] := by decide +kernel

private theorem c1_3Aprefixes : capPods 2 [1,0,1,0,0,3] = [([5,0,2],[0,0,0,0,0,2]),([5,0,5],[0,0,1,0,0,1]),([5,2,0],[0,0,0,0,0,2]),([5,2,5],[1,0,0,0,0,1]),([5,5,0],[0,0,1,0,0,1]),([5,5,2],[1,0,0,0,0,1]),([5,5,5],[1,0,1,0,0,0])] := by decide +kernel
private theorem c1_3AMerge {g : Pod → List (List Nat)} {p : Pod} {ps : List Pod} {w ws : List (List Nat)} (one : g p=w) (rest : ps.flatMap g=ws) : (p::ps).flatMap g=w++ws := by
  rw [List.flatMap_cons,one,rest]
theorem c1_3ACensus : census true [1,0,1,0,0,3] 2 none = c1_3A := by
  exact (congrArg (fun v : List Pod => v.flatMap (readPod true none 2)) c1_3Aprefixes).trans (c1_3AMerge c1_3Ap0 (c1_3AMerge c1_3Ap1 (c1_3AMerge c1_3Ap2 (c1_3AMerge c1_3Ap3 (c1_3AMerge c1_3Ap4 (c1_3AMerge c1_3Ap5 (c1_3AMerge c1_3Ap6 (rfl : ([] : List Pod).flatMap (readPod true none 2) = []))))))))
#print axioms c1_3ACensus

theorem c1_3Bp0 : readPod false (some c1_3K) 2 ([3,0,3],[0,0,0,0,0,2]) = [] := by decide +kernel
theorem c1_3Bp1 : readPod false (some c1_3K) 2 ([3,0,5],[0,0,0,1,0,1]) = [[3,0,5,3,5]] := by decide +kernel
theorem c1_3Bp2 : readPod false (some c1_3K) 2 ([3,3,0],[0,0,0,0,0,2]) = [] := by decide +kernel
theorem c1_3Bp3 : readPod false (some c1_3K) 2 ([3,3,5],[1,0,0,0,0,1]) = [] := by decide +kernel
theorem c1_3Bp4 : readPod false (some c1_3K) 2 ([3,5,0],[0,0,0,1,0,1]) = [] := by decide +kernel
theorem c1_3Bp5 : readPod false (some c1_3K) 2 ([3,5,3],[1,0,0,0,0,1]) = [] := by decide +kernel
theorem c1_3Bp6 : readPod false (some c1_3K) 2 ([3,5,5],[1,0,0,1,0,0]) = [] := by decide +kernel
theorem c1_3Bp7 : readPod false (some c1_3K) 2 ([5,0,3],[0,0,0,1,0,1]) = [] := by decide +kernel

theorem c1_3Bp8 : readPod false (some c1_3K) 2 ([5,0,5],[0,0,0,2,0,0]) = [] := by decide +kernel
theorem c1_3Bp9 : readPod false (some c1_3K) 2 ([5,3,0],[0,0,0,1,0,1]) = [] := by decide +kernel
theorem c1_3Bp10 : readPod false (some c1_3K) 2 ([5,3,3],[1,0,0,0,0,1]) = [] := by decide +kernel
theorem c1_3Bp11 : readPod false (some c1_3K) 2 ([5,3,5],[1,0,0,1,0,0]) = [] := by decide +kernel
theorem c1_3Bp12 : readPod false (some c1_3K) 2 ([5,5,0],[0,0,0,2,0,0]) = [] := by decide +kernel
theorem c1_3Bp13 : readPod false (some c1_3K) 2 ([5,5,3],[1,0,0,1,0,0]) = [] := by decide +kernel

private theorem c1_3Bprefixes : capPods 2 [1,0,0,2,0,2] = [([3,0,3],[0,0,0,0,0,2]),([3,0,5],[0,0,0,1,0,1]),([3,3,0],[0,0,0,0,0,2]),([3,3,5],[1,0,0,0,0,1]),([3,5,0],[0,0,0,1,0,1]),([3,5,3],[1,0,0,0,0,1]),([3,5,5],[1,0,0,1,0,0]),([5,0,3],[0,0,0,1,0,1]),([5,0,5],[0,0,0,2,0,0]),([5,3,0],[0,0,0,1,0,1]),([5,3,3],[1,0,0,0,0,1]),([5,3,5],[1,0,0,1,0,0]),([5,5,0],[0,0,0,2,0,0]),([5,5,3],[1,0,0,1,0,0])] := by decide +kernel
private theorem c1_3BMerge {g : Pod → List (List Nat)} {p : Pod} {ps : List Pod} {w ws : List (List Nat)} (one : g p=w) (rest : ps.flatMap g=ws) : (p::ps).flatMap g=w++ws := by
  rw [List.flatMap_cons,one,rest]
theorem c1_3BCensus : census false [1,0,0,2,0,2] 2 (some c1_3K) = c1_3B := by
  exact (congrArg (fun v : List Pod => v.flatMap (readPod false (some c1_3K) 2)) c1_3Bprefixes).trans (c1_3BMerge c1_3Bp0 (c1_3BMerge c1_3Bp1 (c1_3BMerge c1_3Bp2 (c1_3BMerge c1_3Bp3 (c1_3BMerge c1_3Bp4 (c1_3BMerge c1_3Bp5 (c1_3BMerge c1_3Bp6 (c1_3BMerge c1_3Bp7 (c1_3BMerge c1_3Bp8 (c1_3BMerge c1_3Bp9 (c1_3BMerge c1_3Bp10 (c1_3BMerge c1_3Bp11 (c1_3BMerge c1_3Bp12 (c1_3BMerge c1_3Bp13 (rfl : ([] : List Pod).flatMap (readPod false (some c1_3K) 2) = [])))))))))))))))
#print axioms c1_3BCensus

private theorem c1_3L0 : strongLayout 3 (table34[1]!) [⟨1,1,true⟩,⟨1,2,false⟩,⟨3,2,false⟩] [5,0,2,5,5] [3,0,5,3,5] = ⟨3,5,10,#[2,0,1,2,2,1,0,2,1,2],#[1,2,3,4,0,6,7,8,9,5],#[1,1,1,2,3,4,4,5,6,7],#[2,1,10,50,50,1,2,10,10,10],#[2,3,5],#[true,false,false],true⟩ := by rfl
theorem c1_3reject0 : joinedTest 3 (table34[1]!) [⟨1,1,true⟩,⟨1,2,false⟩,⟨3,2,false⟩] [5,0,2,5,5] [3,0,5,3,5] = false := by
  unfold joinedTest
  rw [c1_3L0]
  all_goals decide +kernel
#print axioms c1_3reject0

end CurvedJ3.AuditSheets34
