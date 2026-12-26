import audit.Square34.C0_18_0

namespace CurvedJ3.AuditSheets34
open CurvedJ3.AuditGap CurvedJ3.AuditPort
set_option maxRecDepth 65536
set_option maxHeartbeats 3000000
theorem c0_18Bp16 : readPod false (some c0_18K) 3 ([5,3,2],[0,0,0,1,0,1,1,0]) = [] := by decide +kernel
theorem c0_18Bp17 : readPod false (some c0_18K) 3 ([5,3,3],[0,0,1,0,0,1,1,0]) = [] := by decide +kernel
theorem c0_18Bp18 : readPod false (some c0_18K) 3 ([5,3,5],[0,0,1,1,0,0,1,0]) = [] := by decide +kernel
theorem c0_18Bp19 : readPod false (some c0_18K) 3 ([5,3,6],[0,0,1,1,0,1,0,0]) = [] := by decide +kernel
theorem c0_18Bp20 : readPod false (some c0_18K) 3 ([5,5,2],[0,0,0,2,0,0,1,0]) = [] := by decide +kernel
theorem c0_18Bp21 : readPod false (some c0_18K) 3 ([5,5,3],[0,0,1,1,0,0,1,0]) = [] := by decide +kernel
theorem c0_18Bp22 : readPod false (some c0_18K) 3 ([5,5,6],[0,0,1,2,0,0,0,0]) = [] := by decide +kernel
theorem c0_18Bp23 : readPod false (some c0_18K) 3 ([5,6,2],[0,0,0,2,0,1,0,0]) = [] := by decide +kernel

theorem c0_18Bp24 : readPod false (some c0_18K) 3 ([5,6,3],[0,0,1,1,0,1,0,0]) = [] := by decide +kernel
theorem c0_18Bp25 : readPod false (some c0_18K) 3 ([5,6,5],[0,0,1,2,0,0,0,0]) = [] := by decide +kernel

private theorem c0_18Bprefixes : capPods 2 [0,0,1,2,0,2,1,0] = [([3,2,3],[0,0,0,0,0,2,1,0]),([3,2,5],[0,0,0,1,0,1,1,0]),([3,2,6],[0,0,0,1,0,2,0,0]),([3,3,2],[0,0,0,0,0,2,1,0]),([3,3,5],[0,0,1,0,0,1,1,0]),([3,3,6],[0,0,1,0,0,2,0,0]),([3,5,2],[0,0,0,1,0,1,1,0]),([3,5,3],[0,0,1,0,0,1,1,0]),([3,5,5],[0,0,1,1,0,0,1,0]),([3,5,6],[0,0,1,1,0,1,0,0]),([3,6,2],[0,0,0,1,0,2,0,0]),([3,6,3],[0,0,1,0,0,2,0,0]),([3,6,5],[0,0,1,1,0,1,0,0]),([5,2,3],[0,0,0,1,0,1,1,0]),([5,2,5],[0,0,0,2,0,0,1,0]),([5,2,6],[0,0,0,2,0,1,0,0]),([5,3,2],[0,0,0,1,0,1,1,0]),([5,3,3],[0,0,1,0,0,1,1,0]),([5,3,5],[0,0,1,1,0,0,1,0]),([5,3,6],[0,0,1,1,0,1,0,0]),([5,5,2],[0,0,0,2,0,0,1,0]),([5,5,3],[0,0,1,1,0,0,1,0]),([5,5,6],[0,0,1,2,0,0,0,0]),([5,6,2],[0,0,0,2,0,1,0,0]),([5,6,3],[0,0,1,1,0,1,0,0]),([5,6,5],[0,0,1,2,0,0,0,0])] := by decide +kernel
private theorem c0_18BMerge {g : Pod → List (List Nat)} {p : Pod} {ps : List Pod} {w ws : List (List Nat)} (one : g p=w) (rest : ps.flatMap g=ws) : (p::ps).flatMap g=w++ws := by
  rw [List.flatMap_cons,one,rest]
theorem c0_18BCensus : census false [0,0,1,2,0,2,1,0] 2 (some c0_18K) = c0_18B := by
  exact (congrArg (fun v : List Pod => v.flatMap (readPod false (some c0_18K) 3)) c0_18Bprefixes).trans (c0_18BMerge c0_18Bp0 (c0_18BMerge c0_18Bp1 (c0_18BMerge c0_18Bp2 (c0_18BMerge c0_18Bp3 (c0_18BMerge c0_18Bp4 (c0_18BMerge c0_18Bp5 (c0_18BMerge c0_18Bp6 (c0_18BMerge c0_18Bp7 (c0_18BMerge c0_18Bp8 (c0_18BMerge c0_18Bp9 (c0_18BMerge c0_18Bp10 (c0_18BMerge c0_18Bp11 (c0_18BMerge c0_18Bp12 (c0_18BMerge c0_18Bp13 (c0_18BMerge c0_18Bp14 (c0_18BMerge c0_18Bp15 (c0_18BMerge c0_18Bp16 (c0_18BMerge c0_18Bp17 (c0_18BMerge c0_18Bp18 (c0_18BMerge c0_18Bp19 (c0_18BMerge c0_18Bp20 (c0_18BMerge c0_18Bp21 (c0_18BMerge c0_18Bp22 (c0_18BMerge c0_18Bp23 (c0_18BMerge c0_18Bp24 (c0_18BMerge c0_18Bp25 (rfl : ([] : List Pod).flatMap (readPod false (some c0_18K) 3) = [])))))))))))))))))))))))))))
#print axioms c0_18BCensus

private theorem c0_18L0 : strongLayout 3 (table34[0]!) [⟨2,0,true⟩,⟨0,3,false⟩,⟨1,2,false⟩,⟨3,1,false⟩] [7,0,4,0,7,7] [3,2,3,5,6,5] = ⟨3,6,12,#[3,0,2,0,3,3,1,1,1,2,3,2],#[1,2,3,4,5,0,7,8,9,10,11,6],#[1,1,1,1,2,3,4,4,5,6,6,7],#[3,2,2,3,59,59,9,9,10,19,19,10],#[2,3,3,4],#[true,false,false,false],false⟩ := by rfl
theorem c0_18reject0 : joinedTest 3 (table34[0]!) [⟨2,0,true⟩,⟨0,3,false⟩,⟨1,2,false⟩,⟨3,1,false⟩] [7,0,4,0,7,7] [3,2,3,5,6,5] = false := by
  unfold joinedTest
  rw [c0_18L0]
  all_goals decide +kernel
#print axioms c0_18reject0

private theorem c0_18L1 : strongLayout 3 (table34[0]!) [⟨2,0,true⟩,⟨0,3,false⟩,⟨1,2,false⟩,⟨3,1,false⟩] [7,0,4,0,7,7] [3,2,5,6,5,3] = ⟨3,6,12,#[3,0,2,0,3,3,1,1,2,3,2,1],#[1,2,3,4,5,0,7,8,9,10,11,6],#[1,1,1,1,2,3,4,4,5,5,6,7],#[3,2,2,3,59,59,9,10,19,19,10,9],#[2,3,3,4],#[true,false,false,false],false⟩ := by rfl
theorem c0_18reject1 : joinedTest 3 (table34[0]!) [⟨2,0,true⟩,⟨0,3,false⟩,⟨1,2,false⟩,⟨3,1,false⟩] [7,0,4,0,7,7] [3,2,5,6,5,3] = false := by
  unfold joinedTest
  rw [c0_18L1]
  all_goals decide +kernel
#print axioms c0_18reject1

end CurvedJ3.AuditSheets34
