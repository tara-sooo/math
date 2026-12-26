import audit.Square34.C0_22_0

namespace CurvedJ3.AuditSheets34
open CurvedJ3.AuditGap CurvedJ3.AuditPort
set_option maxRecDepth 65536
set_option maxHeartbeats 3000000
theorem c0_22Ap11 : readPod true (some c0_22K) 4 ([7,7,2],[2,0,0,0,1,0,0,1]) = [] := by decide +kernel
theorem c0_22Ap12 : readPod true (some c0_22K) 4 ([7,7,4],[2,0,1,0,0,0,0,1]) = [] := by decide +kernel
theorem c0_22Ap13 : readPod true (some c0_22K) 4 ([7,7,7],[2,0,1,0,1,0,0,0]) = [] := by decide +kernel

private theorem c0_22Aprefixes : capPods 2 [2,0,1,0,1,0,0,3] = [([7,0,0],[0,0,1,0,1,0,0,2]),([7,0,2],[1,0,0,0,1,0,0,2]),([7,0,4],[1,0,1,0,0,0,0,2]),([7,0,7],[1,0,1,0,1,0,0,1]),([7,2,0],[1,0,0,0,1,0,0,2]),([7,2,4],[2,0,0,0,0,0,0,2]),([7,2,7],[2,0,0,0,1,0,0,1]),([7,4,0],[1,0,1,0,0,0,0,2]),([7,4,2],[2,0,0,0,0,0,0,2]),([7,4,7],[2,0,1,0,0,0,0,1]),([7,7,0],[1,0,1,0,1,0,0,1]),([7,7,2],[2,0,0,0,1,0,0,1]),([7,7,4],[2,0,1,0,0,0,0,1]),([7,7,7],[2,0,1,0,1,0,0,0])] := by decide +kernel
private theorem c0_22AMerge {g : Pod → List (List Nat)} {p : Pod} {ps : List Pod} {w ws : List (List Nat)} (one : g p=w) (rest : ps.flatMap g=ws) : (p::ps).flatMap g=w++ws := by
  rw [List.flatMap_cons,one,rest]
theorem c0_22ACensus : census true [2,0,1,0,1,0,0,3] 2 (some c0_22K) = c0_22A := by
  exact (congrArg (fun v : List Pod => v.flatMap (readPod true (some c0_22K) 4)) c0_22Aprefixes).trans (c0_22AMerge c0_22Ap0 (c0_22AMerge c0_22Ap1 (c0_22AMerge c0_22Ap2 (c0_22AMerge c0_22Ap3 (c0_22AMerge c0_22Ap4 (c0_22AMerge c0_22Ap5 (c0_22AMerge c0_22Ap6 (c0_22AMerge c0_22Ap7 (c0_22AMerge c0_22Ap8 (c0_22AMerge c0_22Ap9 (c0_22AMerge c0_22Ap10 (c0_22AMerge c0_22Ap11 (c0_22AMerge c0_22Ap12 (c0_22AMerge c0_22Ap13 (rfl : ([] : List Pod).flatMap (readPod true (some c0_22K) 4) = [])))))))))))))))
#print axioms c0_22ACensus

theorem c0_22Bp0 : readPod false none 2 ([3,3,5],[0,0,0,0,0,1,1,0]) = [[3,3,5,5,6],[3,3,5,6,5]] := by decide +kernel
theorem c0_22Bp1 : readPod false none 2 ([3,3,6],[0,0,0,0,0,2,0,0]) = [] := by decide +kernel
theorem c0_22Bp2 : readPod false none 2 ([3,5,3],[0,0,0,0,0,1,1,0]) = [[3,5,3,5,6]] := by decide +kernel
theorem c0_22Bp3 : readPod false none 2 ([3,5,5],[0,0,0,1,0,0,1,0]) = [[3,5,5,3,6]] := by decide +kernel
theorem c0_22Bp4 : readPod false none 2 ([3,5,6],[0,0,0,1,0,1,0,0]) = [] := by decide +kernel
theorem c0_22Bp5 : readPod false none 2 ([3,6,3],[0,0,0,0,0,2,0,0]) = [] := by decide +kernel
theorem c0_22Bp6 : readPod false none 2 ([3,6,5],[0,0,0,1,0,1,0,0]) = [] := by decide +kernel
theorem c0_22Bp7 : readPod false none 2 ([5,3,3],[0,0,0,0,0,1,1,0]) = [] := by decide +kernel

theorem c0_22Bp8 : readPod false none 2 ([5,3,5],[0,0,0,1,0,0,1,0]) = [] := by decide +kernel
theorem c0_22Bp9 : readPod false none 2 ([5,3,6],[0,0,0,1,0,1,0,0]) = [] := by decide +kernel
theorem c0_22Bp10 : readPod false none 2 ([5,5,3],[0,0,0,1,0,0,1,0]) = [] := by decide +kernel
theorem c0_22Bp11 : readPod false none 2 ([5,5,6],[0,0,0,2,0,0,0,0]) = [] := by decide +kernel
theorem c0_22Bp12 : readPod false none 2 ([5,6,3],[0,0,0,1,0,1,0,0]) = [] := by decide +kernel
theorem c0_22Bp13 : readPod false none 2 ([5,6,5],[0,0,0,2,0,0,0,0]) = [] := by decide +kernel

private theorem c0_22Bprefixes : capPods 2 [0,0,0,2,0,2,1,0] = [([3,3,5],[0,0,0,0,0,1,1,0]),([3,3,6],[0,0,0,0,0,2,0,0]),([3,5,3],[0,0,0,0,0,1,1,0]),([3,5,5],[0,0,0,1,0,0,1,0]),([3,5,6],[0,0,0,1,0,1,0,0]),([3,6,3],[0,0,0,0,0,2,0,0]),([3,6,5],[0,0,0,1,0,1,0,0]),([5,3,3],[0,0,0,0,0,1,1,0]),([5,3,5],[0,0,0,1,0,0,1,0]),([5,3,6],[0,0,0,1,0,1,0,0]),([5,5,3],[0,0,0,1,0,0,1,0]),([5,5,6],[0,0,0,2,0,0,0,0]),([5,6,3],[0,0,0,1,0,1,0,0]),([5,6,5],[0,0,0,2,0,0,0,0])] := by decide +kernel
private theorem c0_22BMerge {g : Pod → List (List Nat)} {p : Pod} {ps : List Pod} {w ws : List (List Nat)} (one : g p=w) (rest : ps.flatMap g=ws) : (p::ps).flatMap g=w++ws := by
  rw [List.flatMap_cons,one,rest]
theorem c0_22BCensus : census false [0,0,0,2,0,2,1,0] 2 none = c0_22B := by
  exact (congrArg (fun v : List Pod => v.flatMap (readPod false none 2)) c0_22Bprefixes).trans (c0_22BMerge c0_22Bp0 (c0_22BMerge c0_22Bp1 (c0_22BMerge c0_22Bp2 (c0_22BMerge c0_22Bp3 (c0_22BMerge c0_22Bp4 (c0_22BMerge c0_22Bp5 (c0_22BMerge c0_22Bp6 (c0_22BMerge c0_22Bp7 (c0_22BMerge c0_22Bp8 (c0_22BMerge c0_22Bp9 (c0_22BMerge c0_22Bp10 (c0_22BMerge c0_22Bp11 (c0_22BMerge c0_22Bp12 (c0_22BMerge c0_22Bp13 (rfl : ([] : List Pod).flatMap (readPod false none 2) = [])))))))))))))))
#print axioms c0_22BCensus

private theorem c0_22L0 : strongLayout 3 (table34[0]!) [⟨2,0,true⟩,⟨1,2,false⟩,⟨1,2,false⟩,⟨3,1,false⟩] [7,0,7,0,7,2,4] [3,5,3,5,6] = ⟨3,7,12,#[3,0,3,0,3,1,2,1,2,1,2,3],#[1,2,3,4,5,6,0,8,9,10,11,7],#[1,1,2,2,3,3,3,4,5,6,7,7],#[3,3,3,3,11,10,19,10,10,10,19,11],#[2,3,3,4],#[true,false,false,false],false⟩ := by rfl
theorem c0_22reject0 : joinedTest 3 (table34[0]!) [⟨2,0,true⟩,⟨1,2,false⟩,⟨1,2,false⟩,⟨3,1,false⟩] [7,0,7,0,7,2,4] [3,5,3,5,6] = false := by
  unfold joinedTest
  rw [c0_22L0]
  all_goals decide +kernel
#print axioms c0_22reject0

end CurvedJ3.AuditSheets34
