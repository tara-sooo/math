import audit.Square34.C3_2_0

namespace CurvedJ3.AuditSheets34
open CurvedJ3.AuditGap CurvedJ3.AuditPort
set_option maxRecDepth 65536
set_option maxHeartbeats 3000000
private theorem c3_2Bprefixes : capPods 2 [1,2,0,2,1,0] = [([1,0,1],[0,0,0,2,1,0]),([1,0,3],[0,1,0,1,1,0]),([1,0,4],[0,1,0,2,0,0]),([1,1,0],[0,0,0,2,1,0]),([1,1,3],[1,0,0,1,1,0]),([1,1,4],[1,0,0,2,0,0]),([1,3,0],[0,1,0,1,1,0]),([1,3,1],[1,0,0,1,1,0]),([1,3,3],[1,1,0,0,1,0]),([1,3,4],[1,1,0,1,0,0]),([1,4,0],[0,1,0,2,0,0]),([1,4,1],[1,0,0,2,0,0]),([1,4,3],[1,1,0,1,0,0]),([3,0,1],[0,1,0,1,1,0]),([3,0,3],[0,2,0,0,1,0]),([3,0,4],[0,2,0,1,0,0]),([3,1,0],[0,1,0,1,1,0]),([3,1,1],[1,0,0,1,1,0]),([3,1,3],[1,1,0,0,1,0]),([3,1,4],[1,1,0,1,0,0]),([3,3,0],[0,2,0,0,1,0]),([3,3,1],[1,1,0,0,1,0]),([3,3,4],[1,2,0,0,0,0]),([3,4,0],[0,2,0,1,0,0]),([3,4,1],[1,1,0,1,0,0]),([3,4,3],[1,2,0,0,0,0])] := by decide +kernel
private theorem c3_2BMerge {g : Pod → List (List Nat)} {p : Pod} {ps : List Pod} {w ws : List (List Nat)} (one : g p=w) (rest : ps.flatMap g=ws) : (p::ps).flatMap g=w++ws := by
  rw [List.flatMap_cons,one,rest]
theorem c3_2BCensus : census false [1,2,0,2,1,0] 2 (some c3_2K) = c3_2B := by
  exact (congrArg (fun v : List Pod => v.flatMap (readPod false (some c3_2K) 3)) c3_2Bprefixes).trans (c3_2BMerge c3_2Bp0 (c3_2BMerge c3_2Bp1 (c3_2BMerge c3_2Bp2 (c3_2BMerge c3_2Bp3 (c3_2BMerge c3_2Bp4 (c3_2BMerge c3_2Bp5 (c3_2BMerge c3_2Bp6 (c3_2BMerge c3_2Bp7 (c3_2BMerge c3_2Bp8 (c3_2BMerge c3_2Bp9 (c3_2BMerge c3_2Bp10 (c3_2BMerge c3_2Bp11 (c3_2BMerge c3_2Bp12 (c3_2BMerge c3_2Bp13 (c3_2BMerge c3_2Bp14 (c3_2BMerge c3_2Bp15 (c3_2BMerge c3_2Bp16 (c3_2BMerge c3_2Bp17 (c3_2BMerge c3_2Bp18 (c3_2BMerge c3_2Bp19 (c3_2BMerge c3_2Bp20 (c3_2BMerge c3_2Bp21 (c3_2BMerge c3_2Bp22 (c3_2BMerge c3_2Bp23 (c3_2BMerge c3_2Bp24 (c3_2BMerge c3_2Bp25 (rfl : ([] : List Pod).flatMap (readPod false (some c3_2K) 3) = [])))))))))))))))))))))))))))
#print axioms c3_2BCensus

private theorem c3_2L0 : strongLayout 3 (table34[3]!) [⟨0,3,false⟩,⟨1,2,false⟩,⟨3,1,true⟩] [5,2,5,5] [1,0,1,3,4,3] = ⟨3,4,10,#[2,1,2,2,0,0,0,1,2,1],#[1,2,3,0,5,6,7,8,9,4],#[1,1,2,3,4,4,5,6,6,7],#[10,10,50,50,0,0,1,10,10,1],#[3,3,4],#[false,false,true],true⟩ := by rfl
theorem c3_2reject0 : joinedTest 3 (table34[3]!) [⟨0,3,false⟩,⟨1,2,false⟩,⟨3,1,true⟩] [5,2,5,5] [1,0,1,3,4,3] = false := by
  unfold joinedTest
  rw [c3_2L0]
  all_goals decide +kernel
#print axioms c3_2reject0

private theorem c3_2L1 : strongLayout 3 (table34[3]!) [⟨0,3,false⟩,⟨1,2,false⟩,⟨3,1,true⟩] [5,2,5,5] [1,0,3,4,3,1] = ⟨3,4,10,#[2,1,2,2,0,0,1,2,1,0],#[1,2,3,0,5,6,7,8,9,4],#[1,1,2,3,4,4,5,5,6,7],#[10,10,50,50,0,1,10,10,1,0],#[3,3,4],#[false,false,true],true⟩ := by rfl
theorem c3_2reject1 : joinedTest 3 (table34[3]!) [⟨0,3,false⟩,⟨1,2,false⟩,⟨3,1,true⟩] [5,2,5,5] [1,0,3,4,3,1] = false := by
  unfold joinedTest
  rw [c3_2L1]
  all_goals decide +kernel
#print axioms c3_2reject1

private theorem c3_2L2 : strongLayout 3 (table34[3]!) [⟨0,3,false⟩,⟨1,2,false⟩,⟨3,1,true⟩] [5,2,5,5] [1,3,0,3,1,4] = ⟨3,4,10,#[2,1,2,2,0,1,0,1,0,2],#[1,2,3,0,5,6,7,8,9,4],#[1,1,2,3,4,5,5,6,7,7],#[10,10,50,50,1,1,1,1,2,2],#[3,3,4],#[false,false,true],true⟩ := by rfl
theorem c3_2reject2 : joinedTest 3 (table34[3]!) [⟨0,3,false⟩,⟨1,2,false⟩,⟨3,1,true⟩] [5,2,5,5] [1,3,0,3,1,4] = false := by
  unfold joinedTest
  rw [c3_2L2]
  all_goals decide +kernel
#print axioms c3_2reject2

private theorem c3_2L3 : strongLayout 3 (table34[3]!) [⟨0,3,false⟩,⟨1,2,false⟩,⟨3,1,true⟩] [5,2,5,5] [1,3,0,4,1,3] = ⟨3,4,10,#[2,1,2,2,0,1,0,2,0,1],#[1,2,3,0,5,6,7,8,9,4],#[1,1,2,3,4,5,5,5,6,7],#[10,10,50,50,1,1,2,2,1,1],#[3,3,4],#[false,false,true],true⟩ := by rfl
theorem c3_2reject3 : joinedTest 3 (table34[3]!) [⟨0,3,false⟩,⟨1,2,false⟩,⟨3,1,true⟩] [5,2,5,5] [1,3,0,4,1,3] = false := by
  unfold joinedTest
  rw [c3_2L3]
  all_goals decide +kernel
#print axioms c3_2reject3

end CurvedJ3.AuditSheets34
