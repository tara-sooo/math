import audit.Square34.C0_12_4

namespace CurvedJ3.AuditSheets34
open CurvedJ3.AuditGap CurvedJ3.AuditPort
set_option maxRecDepth 65536
set_option maxHeartbeats 3000000
theorem c0_12Bp36 : readPod false (some c0_12K) 4 ([5,5,4],[1,0,0,2,0,0,1,0]) = [] := by decide +kernel
theorem c0_12Bp37 : readPod false (some c0_12K) 4 ([5,5,6],[1,0,0,2,1,0,0,0]) = [] := by decide +kernel
theorem c0_12Bp38 : readPod false (some c0_12K) 4 ([5,6,0],[0,0,0,2,1,1,0,0]) = [] := by decide +kernel

theorem c0_12Bp39 : readPod false (some c0_12K) 4 ([5,6,3],[1,0,0,1,1,1,0,0]) = [] := by decide +kernel
theorem c0_12Bp40 : readPod false (some c0_12K) 4 ([5,6,4],[1,0,0,2,0,1,0,0]) = [] := by decide +kernel
theorem c0_12Bp41 : readPod false (some c0_12K) 4 ([5,6,5],[1,0,0,2,1,0,0,0]) = [] := by decide +kernel

private theorem c0_12Bprefixes : capPods 2 [1,0,0,2,1,2,1,0] = [([3,0,3],[0,0,0,0,1,2,1,0]),([3,0,4],[0,0,0,1,0,2,1,0]),([3,0,5],[0,0,0,1,1,1,1,0]),([3,0,6],[0,0,0,1,1,2,0,0]),([3,3,0],[0,0,0,0,1,2,1,0]),([3,3,4],[1,0,0,0,0,2,1,0]),([3,3,5],[1,0,0,0,1,1,1,0]),([3,3,6],[1,0,0,0,1,2,0,0]),([3,4,0],[0,0,0,1,0,2,1,0]),([3,4,3],[1,0,0,0,0,2,1,0]),([3,4,5],[1,0,0,1,0,1,1,0]),([3,4,6],[1,0,0,1,0,2,0,0]),([3,5,0],[0,0,0,1,1,1,1,0]),([3,5,3],[1,0,0,0,1,1,1,0]),([3,5,4],[1,0,0,1,0,1,1,0]),([3,5,5],[1,0,0,1,1,0,1,0]),([3,5,6],[1,0,0,1,1,1,0,0]),([3,6,0],[0,0,0,1,1,2,0,0]),([3,6,3],[1,0,0,0,1,2,0,0]),([3,6,4],[1,0,0,1,0,2,0,0]),([3,6,5],[1,0,0,1,1,1,0,0]),([5,0,3],[0,0,0,1,1,1,1,0]),([5,0,4],[0,0,0,2,0,1,1,0]),([5,0,5],[0,0,0,2,1,0,1,0]),([5,0,6],[0,0,0,2,1,1,0,0]),([5,3,0],[0,0,0,1,1,1,1,0]),([5,3,3],[1,0,0,0,1,1,1,0]),([5,3,4],[1,0,0,1,0,1,1,0]),([5,3,5],[1,0,0,1,1,0,1,0]),([5,3,6],[1,0,0,1,1,1,0,0]),([5,4,0],[0,0,0,2,0,1,1,0]),([5,4,3],[1,0,0,1,0,1,1,0]),([5,4,5],[1,0,0,2,0,0,1,0]),([5,4,6],[1,0,0,2,0,1,0,0]),([5,5,0],[0,0,0,2,1,0,1,0]),([5,5,3],[1,0,0,1,1,0,1,0]),([5,5,4],[1,0,0,2,0,0,1,0]),([5,5,6],[1,0,0,2,1,0,0,0]),([5,6,0],[0,0,0,2,1,1,0,0]),([5,6,3],[1,0,0,1,1,1,0,0]),([5,6,4],[1,0,0,2,0,1,0,0]),([5,6,5],[1,0,0,2,1,0,0,0])] := by decide +kernel
private theorem c0_12BMerge {g : Pod → List (List Nat)} {p : Pod} {ps : List Pod} {w ws : List (List Nat)} (one : g p=w) (rest : ps.flatMap g=ws) : (p::ps).flatMap g=w++ws := by
  rw [List.flatMap_cons,one,rest]
theorem c0_12BCensus : census false [1,0,0,2,1,2,1,0] 2 (some c0_12K) = c0_12B := by
  exact (congrArg (fun v : List Pod => v.flatMap (readPod false (some c0_12K) 4)) c0_12Bprefixes).trans (c0_12BMerge c0_12Bp0 (c0_12BMerge c0_12Bp1 (c0_12BMerge c0_12Bp2 (c0_12BMerge c0_12Bp3 (c0_12BMerge c0_12Bp4 (c0_12BMerge c0_12Bp5 (c0_12BMerge c0_12Bp6 (c0_12BMerge c0_12Bp7 (c0_12BMerge c0_12Bp8 (c0_12BMerge c0_12Bp9 (c0_12BMerge c0_12Bp10 (c0_12BMerge c0_12Bp11 (c0_12BMerge c0_12Bp12 (c0_12BMerge c0_12Bp13 (c0_12BMerge c0_12Bp14 (c0_12BMerge c0_12Bp15 (c0_12BMerge c0_12Bp16 (c0_12BMerge c0_12Bp17 (c0_12BMerge c0_12Bp18 (c0_12BMerge c0_12Bp19 (c0_12BMerge c0_12Bp20 (c0_12BMerge c0_12Bp21 (c0_12BMerge c0_12Bp22 (c0_12BMerge c0_12Bp23 (c0_12BMerge c0_12Bp24 (c0_12BMerge c0_12Bp25 (c0_12BMerge c0_12Bp26 (c0_12BMerge c0_12Bp27 (c0_12BMerge c0_12Bp28 (c0_12BMerge c0_12Bp29 (c0_12BMerge c0_12Bp30 (c0_12BMerge c0_12Bp31 (c0_12BMerge c0_12Bp32 (c0_12BMerge c0_12Bp33 (c0_12BMerge c0_12Bp34 (c0_12BMerge c0_12Bp35 (c0_12BMerge c0_12Bp36 (c0_12BMerge c0_12Bp37 (c0_12BMerge c0_12Bp38 (c0_12BMerge c0_12Bp39 (c0_12BMerge c0_12Bp40 (c0_12BMerge c0_12Bp41 (rfl : ([] : List Pod).flatMap (readPod false (some c0_12K) 4) = [])))))))))))))))))))))))))))))))))))))))))))
#print axioms c0_12BCensus

private theorem c0_12L0 : strongLayout 3 (table34[0]!) [⟨1,1,true⟩,⟨1,2,false⟩,⟨0,3,false⟩,⟨3,1,false⟩] [7,0,2,7,7] [3,0,6,3,4,5,5] = ⟨3,5,12,#[3,0,1,3,3,1,0,3,1,2,2,2],#[1,2,3,4,0,6,7,8,9,10,11,5],#[1,1,1,2,3,4,4,4,5,5,6,7],#[3,1,11,59,59,1,3,11,10,18,18,10],#[2,3,3,4],#[true,false,false,false],true⟩ := by rfl
theorem c0_12reject0 : joinedTest 3 (table34[0]!) [⟨1,1,true⟩,⟨1,2,false⟩,⟨0,3,false⟩,⟨3,1,false⟩] [7,0,2,7,7] [3,0,6,3,4,5,5] = false := by
  unfold joinedTest
  rw [c0_12L0]
  all_goals decide +kernel
#print axioms c0_12reject0

end CurvedJ3.AuditSheets34
