import audit.Square34.C0_14_1

namespace CurvedJ3.AuditSheets34
open CurvedJ3.AuditGap CurvedJ3.AuditPort
set_option maxRecDepth 65536
set_option maxHeartbeats 3000000
private theorem c0_14L1 : strongLayout 3 (table34[0]!) [⟨1,1,true⟩,⟨1,2,false⟩,⟨1,2,false⟩,⟨3,1,false⟩] [7,0,4,2,7,7] [3,5,0,6,3,5] = ⟨3,6,12,#[3,0,2,1,3,3,1,2,0,3,1,2],#[1,2,3,4,5,0,7,8,9,10,11,6],#[1,1,1,1,2,3,4,5,5,5,6,7],#[3,2,10,11,59,59,10,2,3,11,10,10],#[2,3,3,4],#[true,false,false,false],true⟩ := by rfl
theorem c0_14reject1 : joinedTest 3 (table34[0]!) [⟨1,1,true⟩,⟨1,2,false⟩,⟨1,2,false⟩,⟨3,1,false⟩] [7,0,4,2,7,7] [3,5,0,6,3,5] = false := by
  unfold joinedTest
  rw [c0_14L1]
  all_goals decide +kernel
#print axioms c0_14reject1

private theorem c0_14L2 : strongLayout 3 (table34[0]!) [⟨1,1,true⟩,⟨1,2,false⟩,⟨1,2,false⟩,⟨3,1,false⟩] [7,0,7,2,7,4] [3,0,3,5,6,5] = ⟨3,6,12,#[3,0,3,1,3,2,1,0,1,2,3,2],#[1,2,3,4,5,0,7,8,9,10,11,6],#[1,1,2,2,3,3,4,4,5,6,6,7],#[3,3,11,11,19,19,1,1,10,19,19,10],#[2,3,3,4],#[true,false,false,false],true⟩ := by rfl
theorem c0_14reject2 : joinedTest 3 (table34[0]!) [⟨1,1,true⟩,⟨1,2,false⟩,⟨1,2,false⟩,⟨3,1,false⟩] [7,0,7,2,7,4] [3,0,3,5,6,5] = false := by
  unfold joinedTest
  rw [c0_14L2]
  all_goals decide +kernel
#print axioms c0_14reject2

private theorem c0_14L3 : strongLayout 3 (table34[0]!) [⟨1,1,true⟩,⟨1,2,false⟩,⟨1,2,false⟩,⟨3,1,false⟩] [7,0,7,2,7,4] [3,5,0,5,3,6] = ⟨3,6,12,#[3,0,3,1,3,2,1,2,0,2,1,3],#[1,2,3,4,5,0,7,8,9,10,11,6],#[1,1,2,2,3,3,4,5,5,6,7,7],#[3,3,11,11,19,19,10,2,2,10,11,11],#[2,3,3,4],#[true,false,false,false],true⟩ := by rfl
theorem c0_14reject3 : joinedTest 3 (table34[0]!) [⟨1,1,true⟩,⟨1,2,false⟩,⟨1,2,false⟩,⟨3,1,false⟩] [7,0,7,2,7,4] [3,5,0,5,3,6] = false := by
  unfold joinedTest
  rw [c0_14L3]
  all_goals decide +kernel
#print axioms c0_14reject3

private theorem c0_14L4 : strongLayout 3 (table34[0]!) [⟨1,1,true⟩,⟨1,2,false⟩,⟨1,2,false⟩,⟨3,1,false⟩] [7,2,0,4,7,7] [3,0,5,3,5,6] = ⟨3,6,12,#[3,1,0,2,3,3,1,0,2,1,2,3],#[1,2,3,4,5,0,7,8,9,10,11,6],#[1,1,1,1,2,3,4,4,5,6,7,7],#[11,1,2,19,59,59,1,2,10,10,19,11],#[2,3,3,4],#[true,false,false,false],true⟩ := by rfl
theorem c0_14reject4 : joinedTest 3 (table34[0]!) [⟨1,1,true⟩,⟨1,2,false⟩,⟨1,2,false⟩,⟨3,1,false⟩] [7,2,0,4,7,7] [3,0,5,3,5,6] = false := by
  unfold joinedTest
  rw [c0_14L4]
  all_goals decide +kernel
#print axioms c0_14reject4

private theorem c0_14L5 : strongLayout 3 (table34[0]!) [⟨1,1,true⟩,⟨1,2,false⟩,⟨1,2,false⟩,⟨3,1,false⟩] [7,2,0,4,7,7] [3,0,5,3,6,5] = ⟨3,6,12,#[3,1,0,2,3,3,1,0,2,1,3,2],#[1,2,3,4,5,0,7,8,9,10,11,6],#[1,1,1,1,2,3,4,4,5,6,6,7],#[11,1,2,19,59,59,1,2,10,11,19,10],#[2,3,3,4],#[true,false,false,false],true⟩ := by rfl
theorem c0_14reject5 : joinedTest 3 (table34[0]!) [⟨1,1,true⟩,⟨1,2,false⟩,⟨1,2,false⟩,⟨3,1,false⟩] [7,2,0,4,7,7] [3,0,5,3,6,5] = false := by
  unfold joinedTest
  rw [c0_14L5]
  all_goals decide +kernel
#print axioms c0_14reject5

end CurvedJ3.AuditSheets34
