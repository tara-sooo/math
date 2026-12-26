import audit.Square34.C1_1_0

namespace CurvedJ3.AuditSheets34
open CurvedJ3.AuditGap CurvedJ3.AuditPort
set_option maxRecDepth 65536
set_option maxHeartbeats 3000000
private theorem c1_1L1 : strongLayout 3 (table34[1]!) [⟨0,2,true⟩,⟨1,2,false⟩,⟨3,2,false⟩] [5,2,5,5] [3,0,5,0,3,5] = ⟨3,4,10,#[2,1,2,2,1,0,2,0,1,2],#[1,2,3,0,5,6,7,8,9,4],#[1,1,2,3,4,4,5,5,6,7],#[10,10,50,50,1,2,2,1,10,10],#[2,3,5],#[true,false,false],false⟩ := by rfl
theorem c1_1reject1 : joinedTest 3 (table34[1]!) [⟨0,2,true⟩,⟨1,2,false⟩,⟨3,2,false⟩] [5,2,5,5] [3,0,5,0,3,5] = false := by
  unfold joinedTest
  rw [c1_1L1]
  all_goals decide +kernel
#print axioms c1_1reject1

private theorem c1_1L2 : strongLayout 3 (table34[1]!) [⟨0,2,true⟩,⟨1,2,false⟩,⟨3,2,false⟩] [5,2,5,5] [3,0,5,3,0,5] = ⟨3,4,10,#[2,1,2,2,1,0,2,1,0,2],#[1,2,3,0,5,6,7,8,9,4],#[1,1,2,3,4,4,5,6,6,7],#[10,10,50,50,1,2,10,1,2,10],#[2,3,5],#[true,false,false],false⟩ := by rfl
theorem c1_1reject2 : joinedTest 3 (table34[1]!) [⟨0,2,true⟩,⟨1,2,false⟩,⟨3,2,false⟩] [5,2,5,5] [3,0,5,3,0,5] = false := by
  unfold joinedTest
  rw [c1_1L2]
  all_goals decide +kernel
#print axioms c1_1reject2

private theorem c1_1L3 : strongLayout 3 (table34[1]!) [⟨0,2,true⟩,⟨1,2,false⟩,⟨3,2,false⟩] [5,2,5,5] [3,0,5,3,5,0] = ⟨3,4,10,#[2,1,2,2,1,0,2,1,2,0],#[1,2,3,0,5,6,7,8,9,4],#[1,1,2,3,4,4,5,6,7,7],#[10,10,50,50,1,2,10,10,2,1],#[2,3,5],#[true,false,false],false⟩ := by rfl
theorem c1_1reject3 : joinedTest 3 (table34[1]!) [⟨0,2,true⟩,⟨1,2,false⟩,⟨3,2,false⟩] [5,2,5,5] [3,0,5,3,5,0] = false := by
  unfold joinedTest
  rw [c1_1L3]
  all_goals decide +kernel
#print axioms c1_1reject3

private theorem c1_1keys : c1_1A.all (fun w => c1_1K.contains (signature true w)) = true := by decide +kernel
private theorem c1_1pairs : pairList c1_1A c1_1B = [([5,2,5,5],[3,0,3,5,0,5]),([5,2,5,5],[3,0,5,0,3,5]),([5,2,5,5],[3,0,5,3,0,5]),([5,2,5,5],[3,0,5,3,5,0])] := by decide +kernel
theorem exclude1_1 : Excludes (table34[1]!) [⟨0,2,true⟩,⟨1,2,false⟩,⟨3,2,false⟩] := by
  apply excluded_left (d:=2) (e:=2) (keys:=c1_1K) (us:=c1_1A) (vs:=c1_1B) (by decide +kernel) (by decide +kernel)
  · exact c1_1ACensus
  · exact c1_1keys
  · exact c1_1BCensus
  · rw [c1_1pairs]
    all_goals simp only [List.any_cons,List.any_nil,c1_1reject0,c1_1reject1,c1_1reject2,c1_1reject3,Bool.false_or]
#print axioms exclude1_1

end CurvedJ3.AuditSheets34
