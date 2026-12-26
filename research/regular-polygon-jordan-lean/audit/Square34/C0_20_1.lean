import audit.Square34.C0_20_0

namespace CurvedJ3.AuditSheets34
open CurvedJ3.AuditGap CurvedJ3.AuditPort
set_option maxRecDepth 65536
set_option maxHeartbeats 3000000
theorem c0_20Bp16 : readPod false (some c0_20K) 3 ([5,3,6],[0,0,0,1,1,1,0,0]) = [] := by decide +kernel
theorem c0_20Bp17 : readPod false (some c0_20K) 3 ([5,4,3],[0,0,0,1,0,1,1,0]) = [] := by decide +kernel
theorem c0_20Bp18 : readPod false (some c0_20K) 3 ([5,4,5],[0,0,0,2,0,0,1,0]) = [] := by decide +kernel
theorem c0_20Bp19 : readPod false (some c0_20K) 3 ([5,4,6],[0,0,0,2,0,1,0,0]) = [] := by decide +kernel
theorem c0_20Bp20 : readPod false (some c0_20K) 3 ([5,5,3],[0,0,0,1,1,0,1,0]) = [] := by decide +kernel
theorem c0_20Bp21 : readPod false (some c0_20K) 3 ([5,5,4],[0,0,0,2,0,0,1,0]) = [] := by decide +kernel
theorem c0_20Bp22 : readPod false (some c0_20K) 3 ([5,5,6],[0,0,0,2,1,0,0,0]) = [] := by decide +kernel
theorem c0_20Bp23 : readPod false (some c0_20K) 3 ([5,6,3],[0,0,0,1,1,1,0,0]) = [] := by decide +kernel

theorem c0_20Bp24 : readPod false (some c0_20K) 3 ([5,6,4],[0,0,0,2,0,1,0,0]) = [] := by decide +kernel
theorem c0_20Bp25 : readPod false (some c0_20K) 3 ([5,6,5],[0,0,0,2,1,0,0,0]) = [] := by decide +kernel

private theorem c0_20Bprefixes : capPods 2 [0,0,0,2,1,2,1,0] = [([3,3,4],[0,0,0,0,0,2,1,0]),([3,3,5],[0,0,0,0,1,1,1,0]),([3,3,6],[0,0,0,0,1,2,0,0]),([3,4,3],[0,0,0,0,0,2,1,0]),([3,4,5],[0,0,0,1,0,1,1,0]),([3,4,6],[0,0,0,1,0,2,0,0]),([3,5,3],[0,0,0,0,1,1,1,0]),([3,5,4],[0,0,0,1,0,1,1,0]),([3,5,5],[0,0,0,1,1,0,1,0]),([3,5,6],[0,0,0,1,1,1,0,0]),([3,6,3],[0,0,0,0,1,2,0,0]),([3,6,4],[0,0,0,1,0,2,0,0]),([3,6,5],[0,0,0,1,1,1,0,0]),([5,3,3],[0,0,0,0,1,1,1,0]),([5,3,4],[0,0,0,1,0,1,1,0]),([5,3,5],[0,0,0,1,1,0,1,0]),([5,3,6],[0,0,0,1,1,1,0,0]),([5,4,3],[0,0,0,1,0,1,1,0]),([5,4,5],[0,0,0,2,0,0,1,0]),([5,4,6],[0,0,0,2,0,1,0,0]),([5,5,3],[0,0,0,1,1,0,1,0]),([5,5,4],[0,0,0,2,0,0,1,0]),([5,5,6],[0,0,0,2,1,0,0,0]),([5,6,3],[0,0,0,1,1,1,0,0]),([5,6,4],[0,0,0,2,0,1,0,0]),([5,6,5],[0,0,0,2,1,0,0,0])] := by decide +kernel
private theorem c0_20BMerge {g : Pod → List (List Nat)} {p : Pod} {ps : List Pod} {w ws : List (List Nat)} (one : g p=w) (rest : ps.flatMap g=ws) : (p::ps).flatMap g=w++ws := by
  rw [List.flatMap_cons,one,rest]
theorem c0_20BCensus : census false [0,0,0,2,1,2,1,0] 2 (some c0_20K) = c0_20B := by
  exact (congrArg (fun v : List Pod => v.flatMap (readPod false (some c0_20K) 3)) c0_20Bprefixes).trans (c0_20BMerge c0_20Bp0 (c0_20BMerge c0_20Bp1 (c0_20BMerge c0_20Bp2 (c0_20BMerge c0_20Bp3 (c0_20BMerge c0_20Bp4 (c0_20BMerge c0_20Bp5 (c0_20BMerge c0_20Bp6 (c0_20BMerge c0_20Bp7 (c0_20BMerge c0_20Bp8 (c0_20BMerge c0_20Bp9 (c0_20BMerge c0_20Bp10 (c0_20BMerge c0_20Bp11 (c0_20BMerge c0_20Bp12 (c0_20BMerge c0_20Bp13 (c0_20BMerge c0_20Bp14 (c0_20BMerge c0_20Bp15 (c0_20BMerge c0_20Bp16 (c0_20BMerge c0_20Bp17 (c0_20BMerge c0_20Bp18 (c0_20BMerge c0_20Bp19 (c0_20BMerge c0_20Bp20 (c0_20BMerge c0_20Bp21 (c0_20BMerge c0_20Bp22 (c0_20BMerge c0_20Bp23 (c0_20BMerge c0_20Bp24 (c0_20BMerge c0_20Bp25 (rfl : ([] : List Pod).flatMap (readPod false (some c0_20K) 3) = [])))))))))))))))))))))))))))
#print axioms c0_20BCensus

private theorem c0_20L0 : strongLayout 3 (table34[0]!) [⟨2,0,true⟩,⟨1,2,false⟩,⟨0,3,false⟩,⟨3,1,false⟩] [7,0,2,0,7,7] [3,4,3,5,6,5] = ⟨3,6,12,#[3,0,1,0,3,3,1,2,1,2,3,2],#[1,2,3,4,5,0,7,8,9,10,11,6],#[1,1,1,1,2,3,4,4,5,6,6,7],#[3,1,1,3,59,59,10,10,10,19,19,10],#[2,3,3,4],#[true,false,false,false],false⟩ := by rfl
theorem c0_20reject0 : joinedTest 3 (table34[0]!) [⟨2,0,true⟩,⟨1,2,false⟩,⟨0,3,false⟩,⟨3,1,false⟩] [7,0,2,0,7,7] [3,4,3,5,6,5] = false := by
  unfold joinedTest
  rw [c0_20L0]
  all_goals decide +kernel
#print axioms c0_20reject0

private theorem c0_20L1 : strongLayout 3 (table34[0]!) [⟨2,0,true⟩,⟨1,2,false⟩,⟨0,3,false⟩,⟨3,1,false⟩] [7,0,2,0,7,7] [3,4,5,5,3,6] = ⟨3,6,12,#[3,0,1,0,3,3,1,2,2,2,1,3],#[1,2,3,4,5,0,7,8,9,10,11,6],#[1,1,1,1,2,3,4,4,5,6,7,7],#[3,1,1,3,59,59,10,18,18,10,11,11],#[2,3,3,4],#[true,false,false,false],false⟩ := by rfl
theorem c0_20reject1 : joinedTest 3 (table34[0]!) [⟨2,0,true⟩,⟨1,2,false⟩,⟨0,3,false⟩,⟨3,1,false⟩] [7,0,2,0,7,7] [3,4,5,5,3,6] = false := by
  unfold joinedTest
  rw [c0_20L1]
  all_goals decide +kernel
#print axioms c0_20reject1

end CurvedJ3.AuditSheets34
