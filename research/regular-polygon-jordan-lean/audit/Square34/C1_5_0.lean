import audit.GapExclude

namespace CurvedJ3.AuditSheets34
open CurvedJ3.AuditGap CurvedJ3.AuditPort
set_option maxRecDepth 65536
set_option maxHeartbeats 3000000
def c1_5A : List (List Nat) := [[5,0,2,0,5,5],[5,0,5,0,5,2]]
def c1_5B : List (List Nat) := [[3,3,5,5],[3,5,3,5]]
def c1_5K : List Nat := [262656,0]

theorem c1_5Ap0 : readPod true (some c1_5K) 3 ([5,0,0],[0,0,1,0,0,2]) = [] := by decide +kernel
theorem c1_5Ap1 : readPod true (some c1_5K) 3 ([5,0,2],[1,0,0,0,0,2]) = [[5,0,2,0,5,5]] := by decide +kernel
theorem c1_5Ap2 : readPod true (some c1_5K) 3 ([5,0,5],[1,0,1,0,0,1]) = [[5,0,5,0,5,2]] := by decide +kernel
theorem c1_5Ap3 : readPod true (some c1_5K) 3 ([5,2,0],[1,0,0,0,0,2]) = [] := by decide +kernel
theorem c1_5Ap4 : readPod true (some c1_5K) 3 ([5,2,5],[2,0,0,0,0,1]) = [] := by decide +kernel
theorem c1_5Ap5 : readPod true (some c1_5K) 3 ([5,5,0],[1,0,1,0,0,1]) = [] := by decide +kernel
theorem c1_5Ap6 : readPod true (some c1_5K) 3 ([5,5,2],[2,0,0,0,0,1]) = [] := by decide +kernel
theorem c1_5Ap7 : readPod true (some c1_5K) 3 ([5,5,5],[2,0,1,0,0,0]) = [] := by decide +kernel

private theorem c1_5Aprefixes : capPods 2 [2,0,1,0,0,3] = [([5,0,0],[0,0,1,0,0,2]),([5,0,2],[1,0,0,0,0,2]),([5,0,5],[1,0,1,0,0,1]),([5,2,0],[1,0,0,0,0,2]),([5,2,5],[2,0,0,0,0,1]),([5,5,0],[1,0,1,0,0,1]),([5,5,2],[2,0,0,0,0,1]),([5,5,5],[2,0,1,0,0,0])] := by decide +kernel
private theorem c1_5AMerge {g : Pod → List (List Nat)} {p : Pod} {ps : List Pod} {w ws : List (List Nat)} (one : g p=w) (rest : ps.flatMap g=ws) : (p::ps).flatMap g=w++ws := by
  rw [List.flatMap_cons,one,rest]
theorem c1_5ACensus : census true [2,0,1,0,0,3] 2 (some c1_5K) = c1_5A := by
  exact (congrArg (fun v : List Pod => v.flatMap (readPod true (some c1_5K) 3)) c1_5Aprefixes).trans (c1_5AMerge c1_5Ap0 (c1_5AMerge c1_5Ap1 (c1_5AMerge c1_5Ap2 (c1_5AMerge c1_5Ap3 (c1_5AMerge c1_5Ap4 (c1_5AMerge c1_5Ap5 (c1_5AMerge c1_5Ap6 (c1_5AMerge c1_5Ap7 (rfl : ([] : List Pod).flatMap (readPod true (some c1_5K) 3) = [])))))))))
#print axioms c1_5ACensus

theorem c1_5Bp0 : readPod false none 1 ([3,3,5],[0,0,0,0,0,1]) = [[3,3,5,5]] := by decide +kernel
theorem c1_5Bp1 : readPod false none 1 ([3,5,3],[0,0,0,0,0,1]) = [[3,5,3,5]] := by decide +kernel
theorem c1_5Bp2 : readPod false none 1 ([3,5,5],[0,0,0,1,0,0]) = [] := by decide +kernel
theorem c1_5Bp3 : readPod false none 1 ([5,3,3],[0,0,0,0,0,1]) = [] := by decide +kernel
theorem c1_5Bp4 : readPod false none 1 ([5,3,5],[0,0,0,1,0,0]) = [] := by decide +kernel
theorem c1_5Bp5 : readPod false none 1 ([5,5,3],[0,0,0,1,0,0]) = [] := by decide +kernel

private theorem c1_5Bprefixes : capPods 2 [0,0,0,2,0,2] = [([3,3,5],[0,0,0,0,0,1]),([3,5,3],[0,0,0,0,0,1]),([3,5,5],[0,0,0,1,0,0]),([5,3,3],[0,0,0,0,0,1]),([5,3,5],[0,0,0,1,0,0]),([5,5,3],[0,0,0,1,0,0])] := by decide +kernel
private theorem c1_5BMerge {g : Pod → List (List Nat)} {p : Pod} {ps : List Pod} {w ws : List (List Nat)} (one : g p=w) (rest : ps.flatMap g=ws) : (p::ps).flatMap g=w++ws := by
  rw [List.flatMap_cons,one,rest]
theorem c1_5BCensus : census false [0,0,0,2,0,2] 2 none = c1_5B := by
  exact (congrArg (fun v : List Pod => v.flatMap (readPod false none 1)) c1_5Bprefixes).trans (c1_5BMerge c1_5Bp0 (c1_5BMerge c1_5Bp1 (c1_5BMerge c1_5Bp2 (c1_5BMerge c1_5Bp3 (c1_5BMerge c1_5Bp4 (c1_5BMerge c1_5Bp5 (rfl : ([] : List Pod).flatMap (readPod false none 1) = [])))))))
#print axioms c1_5BCensus

private theorem c1_5L0 : strongLayout 3 (table34[1]!) [⟨2,0,true⟩,⟨1,2,false⟩,⟨3,2,false⟩] [5,0,2,0,5,5] [3,5,3,5] = ⟨3,6,10,#[2,0,1,0,2,2,1,2,1,2],#[1,2,3,4,5,0,7,8,9,6],#[1,1,1,1,2,3,4,5,6,7],#[2,1,1,2,50,50,10,10,10,10],#[2,3,5],#[true,false,false],false⟩ := by rfl
theorem c1_5reject0 : joinedTest 3 (table34[1]!) [⟨2,0,true⟩,⟨1,2,false⟩,⟨3,2,false⟩] [5,0,2,0,5,5] [3,5,3,5] = false := by
  unfold joinedTest
  rw [c1_5L0]
  all_goals decide +kernel
#print axioms c1_5reject0

private theorem c1_5L1 : strongLayout 3 (table34[1]!) [⟨2,0,true⟩,⟨1,2,false⟩,⟨3,2,false⟩] [5,0,5,0,5,2] [3,5,3,5] = ⟨3,6,10,#[2,0,2,0,2,1,1,2,1,2],#[1,2,3,4,5,0,7,8,9,6],#[1,1,2,2,3,3,4,5,6,7],#[2,2,2,2,10,10,10,10,10,10],#[2,3,5],#[true,false,false],false⟩ := by rfl
theorem c1_5reject1 : joinedTest 3 (table34[1]!) [⟨2,0,true⟩,⟨1,2,false⟩,⟨3,2,false⟩] [5,0,5,0,5,2] [3,5,3,5] = false := by
  unfold joinedTest
  rw [c1_5L1]
  all_goals decide +kernel
#print axioms c1_5reject1

end CurvedJ3.AuditSheets34
