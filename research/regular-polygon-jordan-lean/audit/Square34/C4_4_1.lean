import audit.Square34.C4_4_0

namespace CurvedJ3.AuditSheets34
open CurvedJ3.AuditGap CurvedJ3.AuditPort
set_option maxRecDepth 65536
set_option maxHeartbeats 3000000
private theorem c4_4Bprefixes : capPods 2 [0,2,1,2,1,0] = [([1,1,2],[0,0,0,2,1,0]),([1,1,3],[0,0,1,1,1,0]),([1,1,4],[0,0,1,2,0,0]),([1,2,1],[0,0,0,2,1,0]),([1,2,3],[0,1,0,1,1,0]),([1,2,4],[0,1,0,2,0,0]),([1,3,1],[0,0,1,1,1,0]),([1,3,2],[0,1,0,1,1,0]),([1,3,3],[0,1,1,0,1,0]),([1,3,4],[0,1,1,1,0,0]),([1,4,1],[0,0,1,2,0,0]),([1,4,2],[0,1,0,2,0,0]),([1,4,3],[0,1,1,1,0,0]),([3,1,1],[0,0,1,1,1,0]),([3,1,2],[0,1,0,1,1,0]),([3,1,3],[0,1,1,0,1,0]),([3,1,4],[0,1,1,1,0,0]),([3,2,1],[0,1,0,1,1,0]),([3,2,3],[0,2,0,0,1,0]),([3,2,4],[0,2,0,1,0,0]),([3,3,1],[0,1,1,0,1,0]),([3,3,2],[0,2,0,0,1,0]),([3,3,4],[0,2,1,0,0,0]),([3,4,1],[0,1,1,1,0,0]),([3,4,2],[0,2,0,1,0,0]),([3,4,3],[0,2,1,0,0,0])] := by decide +kernel
private theorem c4_4BMerge {g : Pod → List (List Nat)} {p : Pod} {ps : List Pod} {w ws : List (List Nat)} (one : g p=w) (rest : ps.flatMap g=ws) : (p::ps).flatMap g=w++ws := by
  rw [List.flatMap_cons,one,rest]
theorem c4_4BCensus : census false [0,2,1,2,1,0] 2 (some c4_4K) = c4_4B := by
  exact (congrArg (fun v : List Pod => v.flatMap (readPod false (some c4_4K) 3)) c4_4Bprefixes).trans (c4_4BMerge c4_4Bp0 (c4_4BMerge c4_4Bp1 (c4_4BMerge c4_4Bp2 (c4_4BMerge c4_4Bp3 (c4_4BMerge c4_4Bp4 (c4_4BMerge c4_4Bp5 (c4_4BMerge c4_4Bp6 (c4_4BMerge c4_4Bp7 (c4_4BMerge c4_4Bp8 (c4_4BMerge c4_4Bp9 (c4_4BMerge c4_4Bp10 (c4_4BMerge c4_4Bp11 (c4_4BMerge c4_4Bp12 (c4_4BMerge c4_4Bp13 (c4_4BMerge c4_4Bp14 (c4_4BMerge c4_4Bp15 (c4_4BMerge c4_4Bp16 (c4_4BMerge c4_4Bp17 (c4_4BMerge c4_4Bp18 (c4_4BMerge c4_4Bp19 (c4_4BMerge c4_4Bp20 (c4_4BMerge c4_4Bp21 (c4_4BMerge c4_4Bp22 (c4_4BMerge c4_4Bp23 (c4_4BMerge c4_4Bp24 (c4_4BMerge c4_4Bp25 (rfl : ([] : List Pod).flatMap (readPod false (some c4_4K) 3) = [])))))))))))))))))))))))))))
#print axioms c4_4BCensus

private theorem c4_4L0 : strongLayout 3 (table34[4]!) [⟨1,2,false⟩,⟨0,3,true⟩,⟨3,1,false⟩] [5,0,5,5] [1,2,1,3,4,3] = ⟨3,4,10,#[2,0,2,2,0,1,0,1,2,1],#[1,2,3,0,5,6,7,8,9,4],#[1,1,2,3,4,4,5,6,6,7],#[2,2,50,50,1,1,1,10,10,1],#[3,3,4],#[false,true,false],false⟩ := by rfl
theorem c4_4reject0 : joinedTest 3 (table34[4]!) [⟨1,2,false⟩,⟨0,3,true⟩,⟨3,1,false⟩] [5,0,5,5] [1,2,1,3,4,3] = false := by
  unfold joinedTest
  rw [c4_4L0]
  all_goals decide +kernel
#print axioms c4_4reject0

private theorem c4_4L1 : strongLayout 3 (table34[4]!) [⟨1,2,false⟩,⟨0,3,true⟩,⟨3,1,false⟩] [5,0,5,5] [1,2,3,3,1,4] = ⟨3,4,10,#[2,0,2,2,0,1,1,1,0,2],#[1,2,3,0,5,6,7,8,9,4],#[1,1,2,3,4,4,5,6,7,7],#[2,2,50,50,1,9,9,1,2,2],#[3,3,4],#[false,true,false],false⟩ := by rfl
theorem c4_4reject1 : joinedTest 3 (table34[4]!) [⟨1,2,false⟩,⟨0,3,true⟩,⟨3,1,false⟩] [5,0,5,5] [1,2,3,3,1,4] = false := by
  unfold joinedTest
  rw [c4_4L1]
  all_goals decide +kernel
#print axioms c4_4reject1

private theorem c4_4L2 : strongLayout 3 (table34[4]!) [⟨1,2,false⟩,⟨0,3,true⟩,⟨3,1,false⟩] [5,0,5,5] [1,2,4,3,1,3] = ⟨3,4,10,#[2,0,2,2,0,1,2,1,0,1],#[1,2,3,0,5,6,7,8,9,4],#[1,1,2,3,4,4,4,5,6,7],#[2,2,50,50,1,10,10,1,1,1],#[3,3,4],#[false,true,false],false⟩ := by rfl
theorem c4_4reject2 : joinedTest 3 (table34[4]!) [⟨1,2,false⟩,⟨0,3,true⟩,⟨3,1,false⟩] [5,0,5,5] [1,2,4,3,1,3] = false := by
  unfold joinedTest
  rw [c4_4L2]
  all_goals decide +kernel
#print axioms c4_4reject2

private theorem c4_4L3 : strongLayout 3 (table34[4]!) [⟨1,2,false⟩,⟨0,3,true⟩,⟨3,1,false⟩] [5,0,5,5] [1,3,2,3,1,4] = ⟨3,4,10,#[2,0,2,2,0,1,1,1,0,2],#[1,2,3,0,5,6,7,8,9,4],#[1,1,2,3,4,5,5,6,7,7],#[2,2,50,50,1,9,9,1,2,2],#[3,3,4],#[false,true,false],false⟩ := by rfl
theorem c4_4reject3 : joinedTest 3 (table34[4]!) [⟨1,2,false⟩,⟨0,3,true⟩,⟨3,1,false⟩] [5,0,5,5] [1,3,2,3,1,4] = false := by
  unfold joinedTest
  rw [c4_4L3]
  all_goals decide +kernel
#print axioms c4_4reject3

end CurvedJ3.AuditSheets34
