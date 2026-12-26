import audit.Square34.C0_10_4

namespace CurvedJ3.AuditSheets34
open CurvedJ3.AuditGap CurvedJ3.AuditPort
set_option maxRecDepth 65536
set_option maxHeartbeats 3000000
theorem c0_10Bp37 : readPod false (some c0_10K) 4 ([5,5,6],[1,0,1,2,0,0,0,0]) = [] := by decide +kernel
theorem c0_10Bp38 : readPod false (some c0_10K) 4 ([5,6,0],[0,0,1,2,0,1,0,0]) = [] := by decide +kernel
theorem c0_10Bp39 : readPod false (some c0_10K) 4 ([5,6,2],[1,0,0,2,0,1,0,0]) = [] := by decide +kernel

theorem c0_10Bp40 : readPod false (some c0_10K) 4 ([5,6,3],[1,0,1,1,0,1,0,0]) = [] := by decide +kernel
theorem c0_10Bp41 : readPod false (some c0_10K) 4 ([5,6,5],[1,0,1,2,0,0,0,0]) = [] := by decide +kernel

private theorem c0_10Bprefixes : capPods 2 [1,0,1,2,0,2,1,0] = [([3,0,2],[0,0,0,1,0,2,1,0]),([3,0,3],[0,0,1,0,0,2,1,0]),([3,0,5],[0,0,1,1,0,1,1,0]),([3,0,6],[0,0,1,1,0,2,0,0]),([3,2,0],[0,0,0,1,0,2,1,0]),([3,2,3],[1,0,0,0,0,2,1,0]),([3,2,5],[1,0,0,1,0,1,1,0]),([3,2,6],[1,0,0,1,0,2,0,0]),([3,3,0],[0,0,1,0,0,2,1,0]),([3,3,2],[1,0,0,0,0,2,1,0]),([3,3,5],[1,0,1,0,0,1,1,0]),([3,3,6],[1,0,1,0,0,2,0,0]),([3,5,0],[0,0,1,1,0,1,1,0]),([3,5,2],[1,0,0,1,0,1,1,0]),([3,5,3],[1,0,1,0,0,1,1,0]),([3,5,5],[1,0,1,1,0,0,1,0]),([3,5,6],[1,0,1,1,0,1,0,0]),([3,6,0],[0,0,1,1,0,2,0,0]),([3,6,2],[1,0,0,1,0,2,0,0]),([3,6,3],[1,0,1,0,0,2,0,0]),([3,6,5],[1,0,1,1,0,1,0,0]),([5,0,2],[0,0,0,2,0,1,1,0]),([5,0,3],[0,0,1,1,0,1,1,0]),([5,0,5],[0,0,1,2,0,0,1,0]),([5,0,6],[0,0,1,2,0,1,0,0]),([5,2,0],[0,0,0,2,0,1,1,0]),([5,2,3],[1,0,0,1,0,1,1,0]),([5,2,5],[1,0,0,2,0,0,1,0]),([5,2,6],[1,0,0,2,0,1,0,0]),([5,3,0],[0,0,1,1,0,1,1,0]),([5,3,2],[1,0,0,1,0,1,1,0]),([5,3,3],[1,0,1,0,0,1,1,0]),([5,3,5],[1,0,1,1,0,0,1,0]),([5,3,6],[1,0,1,1,0,1,0,0]),([5,5,0],[0,0,1,2,0,0,1,0]),([5,5,2],[1,0,0,2,0,0,1,0]),([5,5,3],[1,0,1,1,0,0,1,0]),([5,5,6],[1,0,1,2,0,0,0,0]),([5,6,0],[0,0,1,2,0,1,0,0]),([5,6,2],[1,0,0,2,0,1,0,0]),([5,6,3],[1,0,1,1,0,1,0,0]),([5,6,5],[1,0,1,2,0,0,0,0])] := by decide +kernel
private theorem c0_10BMerge {g : Pod → List (List Nat)} {p : Pod} {ps : List Pod} {w ws : List (List Nat)} (one : g p=w) (rest : ps.flatMap g=ws) : (p::ps).flatMap g=w++ws := by
  rw [List.flatMap_cons,one,rest]
theorem c0_10BCensus : census false [1,0,1,2,0,2,1,0] 2 (some c0_10K) = c0_10B := by
  exact (congrArg (fun v : List Pod => v.flatMap (readPod false (some c0_10K) 4)) c0_10Bprefixes).trans (c0_10BMerge c0_10Bp0 (c0_10BMerge c0_10Bp1 (c0_10BMerge c0_10Bp2 (c0_10BMerge c0_10Bp3 (c0_10BMerge c0_10Bp4 (c0_10BMerge c0_10Bp5 (c0_10BMerge c0_10Bp6 (c0_10BMerge c0_10Bp7 (c0_10BMerge c0_10Bp8 (c0_10BMerge c0_10Bp9 (c0_10BMerge c0_10Bp10 (c0_10BMerge c0_10Bp11 (c0_10BMerge c0_10Bp12 (c0_10BMerge c0_10Bp13 (c0_10BMerge c0_10Bp14 (c0_10BMerge c0_10Bp15 (c0_10BMerge c0_10Bp16 (c0_10BMerge c0_10Bp17 (c0_10BMerge c0_10Bp18 (c0_10BMerge c0_10Bp19 (c0_10BMerge c0_10Bp20 (c0_10BMerge c0_10Bp21 (c0_10BMerge c0_10Bp22 (c0_10BMerge c0_10Bp23 (c0_10BMerge c0_10Bp24 (c0_10BMerge c0_10Bp25 (c0_10BMerge c0_10Bp26 (c0_10BMerge c0_10Bp27 (c0_10BMerge c0_10Bp28 (c0_10BMerge c0_10Bp29 (c0_10BMerge c0_10Bp30 (c0_10BMerge c0_10Bp31 (c0_10BMerge c0_10Bp32 (c0_10BMerge c0_10Bp33 (c0_10BMerge c0_10Bp34 (c0_10BMerge c0_10Bp35 (c0_10BMerge c0_10Bp36 (c0_10BMerge c0_10Bp37 (c0_10BMerge c0_10Bp38 (c0_10BMerge c0_10Bp39 (c0_10BMerge c0_10Bp40 (c0_10BMerge c0_10Bp41 (rfl : ([] : List Pod).flatMap (readPod false (some c0_10K) 4) = [])))))))))))))))))))))))))))))))))))))))))))
#print axioms c0_10BCensus

private theorem c0_10L0 : strongLayout 3 (table34[0]!) [⟨1,1,true⟩,⟨0,3,false⟩,⟨1,2,false⟩,⟨3,1,false⟩] [7,0,4,7,7] [3,2,3,5,0,6,5] = ⟨3,5,12,#[3,0,2,3,3,1,1,1,2,0,3,2],#[1,2,3,4,0,6,7,8,9,10,11,5],#[1,1,1,2,3,4,4,5,6,6,6,7],#[3,2,19,59,59,9,9,10,2,3,19,10],#[2,3,3,4],#[true,false,false,false],true⟩ := by rfl
theorem c0_10reject0 : joinedTest 3 (table34[0]!) [⟨1,1,true⟩,⟨0,3,false⟩,⟨1,2,false⟩,⟨3,1,false⟩] [7,0,4,7,7] [3,2,3,5,0,6,5] = false := by
  unfold joinedTest
  rw [c0_10L0]
  all_goals decide +kernel
#print axioms c0_10reject0

end CurvedJ3.AuditSheets34
