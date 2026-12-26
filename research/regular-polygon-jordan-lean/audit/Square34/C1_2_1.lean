import audit.Square34.C1_2_0

namespace CurvedJ3.AuditSheets34
open CurvedJ3.AuditGap CurvedJ3.AuditPort
set_option maxRecDepth 65536
set_option maxHeartbeats 3000000
private theorem c1_2Bprefixes : capPods 2 [1,0,1,2,0,2] = [([3,0,2],[0,0,0,1,0,2]),([3,0,3],[0,0,1,0,0,2]),([3,0,5],[0,0,1,1,0,1]),([3,2,0],[0,0,0,1,0,2]),([3,2,3],[1,0,0,0,0,2]),([3,2,5],[1,0,0,1,0,1]),([3,3,0],[0,0,1,0,0,2]),([3,3,2],[1,0,0,0,0,2]),([3,3,5],[1,0,1,0,0,1]),([3,5,0],[0,0,1,1,0,1]),([3,5,2],[1,0,0,1,0,1]),([3,5,3],[1,0,1,0,0,1]),([3,5,5],[1,0,1,1,0,0]),([5,0,2],[0,0,0,2,0,1]),([5,0,3],[0,0,1,1,0,1]),([5,0,5],[0,0,1,2,0,0]),([5,2,0],[0,0,0,2,0,1]),([5,2,3],[1,0,0,1,0,1]),([5,2,5],[1,0,0,2,0,0]),([5,3,0],[0,0,1,1,0,1]),([5,3,2],[1,0,0,1,0,1]),([5,3,3],[1,0,1,0,0,1]),([5,3,5],[1,0,1,1,0,0]),([5,5,0],[0,0,1,2,0,0]),([5,5,2],[1,0,0,2,0,0]),([5,5,3],[1,0,1,1,0,0])] := by decide +kernel
private theorem c1_2BMerge {g : Pod → List (List Nat)} {p : Pod} {ps : List Pod} {w ws : List (List Nat)} (one : g p=w) (rest : ps.flatMap g=ws) : (p::ps).flatMap g=w++ws := by
  rw [List.flatMap_cons,one,rest]
theorem c1_2BCensus : census false [1,0,1,2,0,2] 2 (some c1_2K) = c1_2B := by
  exact (congrArg (fun v : List Pod => v.flatMap (readPod false (some c1_2K) 3)) c1_2Bprefixes).trans (c1_2BMerge c1_2Bp0 (c1_2BMerge c1_2Bp1 (c1_2BMerge c1_2Bp2 (c1_2BMerge c1_2Bp3 (c1_2BMerge c1_2Bp4 (c1_2BMerge c1_2Bp5 (c1_2BMerge c1_2Bp6 (c1_2BMerge c1_2Bp7 (c1_2BMerge c1_2Bp8 (c1_2BMerge c1_2Bp9 (c1_2BMerge c1_2Bp10 (c1_2BMerge c1_2Bp11 (c1_2BMerge c1_2Bp12 (c1_2BMerge c1_2Bp13 (c1_2BMerge c1_2Bp14 (c1_2BMerge c1_2Bp15 (c1_2BMerge c1_2Bp16 (c1_2BMerge c1_2Bp17 (c1_2BMerge c1_2Bp18 (c1_2BMerge c1_2Bp19 (c1_2BMerge c1_2Bp20 (c1_2BMerge c1_2Bp21 (c1_2BMerge c1_2Bp22 (c1_2BMerge c1_2Bp23 (c1_2BMerge c1_2Bp24 (c1_2BMerge c1_2Bp25 (rfl : ([] : List Pod).flatMap (readPod false (some c1_2K) 3) = [])))))))))))))))))))))))))))
#print axioms c1_2BCensus

private theorem c1_2L0 : strongLayout 3 (table34[1]!) [⟨1,1,true⟩,⟨0,3,false⟩,⟨3,2,false⟩] [5,0,5,5] [3,0,2,5,3,5] = ⟨3,4,10,#[2,0,2,2,1,0,1,2,1,2],#[1,2,3,0,5,6,7,8,9,4],#[1,1,2,3,4,4,4,5,6,7],#[2,2,50,50,1,1,10,10,10,10],#[2,3,5],#[true,false,false],true⟩ := by rfl
theorem c1_2reject0 : joinedTest 3 (table34[1]!) [⟨1,1,true⟩,⟨0,3,false⟩,⟨3,2,false⟩] [5,0,5,5] [3,0,2,5,3,5] = false := by
  unfold joinedTest
  rw [c1_2L0]
  all_goals decide +kernel
#print axioms c1_2reject0

private theorem c1_2L1 : strongLayout 3 (table34[1]!) [⟨1,1,true⟩,⟨0,3,false⟩,⟨3,2,false⟩] [5,0,5,5] [3,0,3,5,2,5] = ⟨3,4,10,#[2,0,2,2,1,0,1,2,1,2],#[1,2,3,0,5,6,7,8,9,4],#[1,1,2,3,4,4,5,6,6,7],#[2,2,50,50,1,1,10,10,10,10],#[2,3,5],#[true,false,false],true⟩ := by rfl
theorem c1_2reject1 : joinedTest 3 (table34[1]!) [⟨1,1,true⟩,⟨0,3,false⟩,⟨3,2,false⟩] [5,0,5,5] [3,0,3,5,2,5] = false := by
  unfold joinedTest
  rw [c1_2L1]
  all_goals decide +kernel
#print axioms c1_2reject1

private theorem c1_2L2 : strongLayout 3 (table34[1]!) [⟨1,1,true⟩,⟨0,3,false⟩,⟨3,2,false⟩] [5,0,5,5] [3,2,3,5,0,5] = ⟨3,4,10,#[2,0,2,2,1,1,1,2,0,2],#[1,2,3,0,5,6,7,8,9,4],#[1,1,2,3,4,4,5,6,6,7],#[2,2,50,50,9,9,10,2,2,10],#[2,3,5],#[true,false,false],true⟩ := by rfl
theorem c1_2reject2 : joinedTest 3 (table34[1]!) [⟨1,1,true⟩,⟨0,3,false⟩,⟨3,2,false⟩] [5,0,5,5] [3,2,3,5,0,5] = false := by
  unfold joinedTest
  rw [c1_2L2]
  all_goals decide +kernel
#print axioms c1_2reject2

private theorem c1_2L3 : strongLayout 3 (table34[1]!) [⟨1,1,true⟩,⟨0,3,false⟩,⟨3,2,false⟩] [5,0,5,5] [3,2,5,0,5,3] = ⟨3,4,10,#[2,0,2,2,1,1,2,0,2,1],#[1,2,3,0,5,6,7,8,9,4],#[1,1,2,3,4,4,5,5,6,7],#[2,2,50,50,9,10,2,2,10,9],#[2,3,5],#[true,false,false],true⟩ := by rfl
theorem c1_2reject3 : joinedTest 3 (table34[1]!) [⟨1,1,true⟩,⟨0,3,false⟩,⟨3,2,false⟩] [5,0,5,5] [3,2,5,0,5,3] = false := by
  unfold joinedTest
  rw [c1_2L3]
  all_goals decide +kernel
#print axioms c1_2reject3

end CurvedJ3.AuditSheets34
