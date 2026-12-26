import audit.Square34.C0_14_0

namespace CurvedJ3.AuditSheets34
open CurvedJ3.AuditGap CurvedJ3.AuditPort
set_option maxRecDepth 65536
set_option maxHeartbeats 3000000
theorem c0_14Bp8 : readPod false (some c0_14K) 3 ([3,5,5],[1,0,0,1,0,0,1,0]) = [] := by decide +kernel
theorem c0_14Bp9 : readPod false (some c0_14K) 3 ([3,5,6],[1,0,0,1,0,1,0,0]) = [] := by decide +kernel
theorem c0_14Bp10 : readPod false (some c0_14K) 3 ([3,6,0],[0,0,0,1,0,2,0,0]) = [] := by decide +kernel
theorem c0_14Bp11 : readPod false (some c0_14K) 3 ([3,6,3],[1,0,0,0,0,2,0,0]) = [] := by decide +kernel
theorem c0_14Bp12 : readPod false (some c0_14K) 3 ([3,6,5],[1,0,0,1,0,1,0,0]) = [] := by decide +kernel
theorem c0_14Bp13 : readPod false (some c0_14K) 3 ([5,0,3],[0,0,0,1,0,1,1,0]) = [] := by decide +kernel
theorem c0_14Bp14 : readPod false (some c0_14K) 3 ([5,0,5],[0,0,0,2,0,0,1,0]) = [] := by decide +kernel
theorem c0_14Bp15 : readPod false (some c0_14K) 3 ([5,0,6],[0,0,0,2,0,1,0,0]) = [] := by decide +kernel

theorem c0_14Bp16 : readPod false (some c0_14K) 3 ([5,3,0],[0,0,0,1,0,1,1,0]) = [] := by decide +kernel
theorem c0_14Bp17 : readPod false (some c0_14K) 3 ([5,3,3],[1,0,0,0,0,1,1,0]) = [] := by decide +kernel
theorem c0_14Bp18 : readPod false (some c0_14K) 3 ([5,3,5],[1,0,0,1,0,0,1,0]) = [] := by decide +kernel
theorem c0_14Bp19 : readPod false (some c0_14K) 3 ([5,3,6],[1,0,0,1,0,1,0,0]) = [] := by decide +kernel
theorem c0_14Bp20 : readPod false (some c0_14K) 3 ([5,5,0],[0,0,0,2,0,0,1,0]) = [] := by decide +kernel
theorem c0_14Bp21 : readPod false (some c0_14K) 3 ([5,5,3],[1,0,0,1,0,0,1,0]) = [] := by decide +kernel
theorem c0_14Bp22 : readPod false (some c0_14K) 3 ([5,5,6],[1,0,0,2,0,0,0,0]) = [] := by decide +kernel
theorem c0_14Bp23 : readPod false (some c0_14K) 3 ([5,6,0],[0,0,0,2,0,1,0,0]) = [] := by decide +kernel

theorem c0_14Bp24 : readPod false (some c0_14K) 3 ([5,6,3],[1,0,0,1,0,1,0,0]) = [] := by decide +kernel
theorem c0_14Bp25 : readPod false (some c0_14K) 3 ([5,6,5],[1,0,0,2,0,0,0,0]) = [] := by decide +kernel

private theorem c0_14Bprefixes : capPods 2 [1,0,0,2,0,2,1,0] = [([3,0,3],[0,0,0,0,0,2,1,0]),([3,0,5],[0,0,0,1,0,1,1,0]),([3,0,6],[0,0,0,1,0,2,0,0]),([3,3,0],[0,0,0,0,0,2,1,0]),([3,3,5],[1,0,0,0,0,1,1,0]),([3,3,6],[1,0,0,0,0,2,0,0]),([3,5,0],[0,0,0,1,0,1,1,0]),([3,5,3],[1,0,0,0,0,1,1,0]),([3,5,5],[1,0,0,1,0,0,1,0]),([3,5,6],[1,0,0,1,0,1,0,0]),([3,6,0],[0,0,0,1,0,2,0,0]),([3,6,3],[1,0,0,0,0,2,0,0]),([3,6,5],[1,0,0,1,0,1,0,0]),([5,0,3],[0,0,0,1,0,1,1,0]),([5,0,5],[0,0,0,2,0,0,1,0]),([5,0,6],[0,0,0,2,0,1,0,0]),([5,3,0],[0,0,0,1,0,1,1,0]),([5,3,3],[1,0,0,0,0,1,1,0]),([5,3,5],[1,0,0,1,0,0,1,0]),([5,3,6],[1,0,0,1,0,1,0,0]),([5,5,0],[0,0,0,2,0,0,1,0]),([5,5,3],[1,0,0,1,0,0,1,0]),([5,5,6],[1,0,0,2,0,0,0,0]),([5,6,0],[0,0,0,2,0,1,0,0]),([5,6,3],[1,0,0,1,0,1,0,0]),([5,6,5],[1,0,0,2,0,0,0,0])] := by decide +kernel
private theorem c0_14BMerge {g : Pod → List (List Nat)} {p : Pod} {ps : List Pod} {w ws : List (List Nat)} (one : g p=w) (rest : ps.flatMap g=ws) : (p::ps).flatMap g=w++ws := by
  rw [List.flatMap_cons,one,rest]
theorem c0_14BCensus : census false [1,0,0,2,0,2,1,0] 2 (some c0_14K) = c0_14B := by
  exact (congrArg (fun v : List Pod => v.flatMap (readPod false (some c0_14K) 3)) c0_14Bprefixes).trans (c0_14BMerge c0_14Bp0 (c0_14BMerge c0_14Bp1 (c0_14BMerge c0_14Bp2 (c0_14BMerge c0_14Bp3 (c0_14BMerge c0_14Bp4 (c0_14BMerge c0_14Bp5 (c0_14BMerge c0_14Bp6 (c0_14BMerge c0_14Bp7 (c0_14BMerge c0_14Bp8 (c0_14BMerge c0_14Bp9 (c0_14BMerge c0_14Bp10 (c0_14BMerge c0_14Bp11 (c0_14BMerge c0_14Bp12 (c0_14BMerge c0_14Bp13 (c0_14BMerge c0_14Bp14 (c0_14BMerge c0_14Bp15 (c0_14BMerge c0_14Bp16 (c0_14BMerge c0_14Bp17 (c0_14BMerge c0_14Bp18 (c0_14BMerge c0_14Bp19 (c0_14BMerge c0_14Bp20 (c0_14BMerge c0_14Bp21 (c0_14BMerge c0_14Bp22 (c0_14BMerge c0_14Bp23 (c0_14BMerge c0_14Bp24 (c0_14BMerge c0_14Bp25 (rfl : ([] : List Pod).flatMap (readPod false (some c0_14K) 3) = [])))))))))))))))))))))))))))
#print axioms c0_14BCensus

private theorem c0_14L0 : strongLayout 3 (table34[0]!) [⟨1,1,true⟩,⟨1,2,false⟩,⟨1,2,false⟩,⟨3,1,false⟩] [7,0,2,4,7,7] [3,0,6,5,3,5] = ⟨3,6,12,#[3,0,1,2,3,3,1,0,3,2,1,2],#[1,2,3,4,5,0,7,8,9,10,11,6],#[1,1,1,1,2,3,4,4,4,5,6,7],#[3,1,10,19,59,59,1,3,19,10,10,10],#[2,3,3,4],#[true,false,false,false],true⟩ := by rfl
theorem c0_14reject0 : joinedTest 3 (table34[0]!) [⟨1,1,true⟩,⟨1,2,false⟩,⟨1,2,false⟩,⟨3,1,false⟩] [7,0,2,4,7,7] [3,0,6,5,3,5] = false := by
  unfold joinedTest
  rw [c0_14L0]
  all_goals decide +kernel
#print axioms c0_14reject0

end CurvedJ3.AuditSheets34
