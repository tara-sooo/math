import audit.Square34.C0_4_18

namespace CurvedJ3.AuditSheets34
open CurvedJ3.AuditGap CurvedJ3.AuditPort
set_option maxRecDepth 65536
set_option maxHeartbeats 3000000
private theorem c0_4L1 : strongLayout 3 (table34[0]!) [⟨0,2,true⟩,⟨1,2,false⟩,⟨0,3,false⟩,⟨3,1,false⟩] [7,2,7,7] [3,0,3,4,6,5,0,5] = ⟨3,4,12,#[3,1,3,3,1,0,1,2,3,2,0,2],#[1,2,3,0,5,6,7,8,9,10,11,4],#[1,1,2,3,4,4,5,5,5,6,6,7],#[11,11,59,59,1,1,10,19,19,2,2,10],#[2,3,3,4],#[true,false,false,false],false⟩ := by rfl
theorem c0_4reject1 : joinedTest 3 (table34[0]!) [⟨0,2,true⟩,⟨1,2,false⟩,⟨0,3,false⟩,⟨3,1,false⟩] [7,2,7,7] [3,0,3,4,6,5,0,5] = false := by
  unfold joinedTest
  rw [c0_4L1]
  all_goals decide +kernel
#print axioms c0_4reject1

private theorem c0_4L2 : strongLayout 3 (table34[0]!) [⟨0,2,true⟩,⟨1,2,false⟩,⟨0,3,false⟩,⟨3,1,false⟩] [7,2,7,7] [3,0,3,5,0,4,6,5] = ⟨3,4,12,#[3,1,3,3,1,0,1,2,0,2,3,2],#[1,2,3,0,5,6,7,8,9,10,11,4],#[1,1,2,3,4,4,5,6,6,6,6,7],#[11,11,59,59,1,1,10,2,2,19,19,10],#[2,3,3,4],#[true,false,false,false],false⟩ := by rfl
theorem c0_4reject2 : joinedTest 3 (table34[0]!) [⟨0,2,true⟩,⟨1,2,false⟩,⟨0,3,false⟩,⟨3,1,false⟩] [7,2,7,7] [3,0,3,5,0,4,6,5] = false := by
  unfold joinedTest
  rw [c0_4L2]
  all_goals decide +kernel
#print axioms c0_4reject2

private theorem c0_4L3 : strongLayout 3 (table34[0]!) [⟨0,2,true⟩,⟨1,2,false⟩,⟨0,3,false⟩,⟨3,1,false⟩] [7,2,7,7] [3,0,4,0,3,5,6,5] = ⟨3,4,12,#[3,1,3,3,1,0,2,0,1,2,3,2],#[1,2,3,0,5,6,7,8,9,10,11,4],#[1,1,2,3,4,4,4,4,5,6,6,7],#[11,11,59,59,1,2,2,1,10,19,19,10],#[2,3,3,4],#[true,false,false,false],false⟩ := by rfl
theorem c0_4reject3 : joinedTest 3 (table34[0]!) [⟨0,2,true⟩,⟨1,2,false⟩,⟨0,3,false⟩,⟨3,1,false⟩] [7,2,7,7] [3,0,4,0,3,5,6,5] = false := by
  unfold joinedTest
  rw [c0_4L3]
  all_goals decide +kernel
#print axioms c0_4reject3

private theorem c0_4L4 : strongLayout 3 (table34[0]!) [⟨0,2,true⟩,⟨1,2,false⟩,⟨0,3,false⟩,⟨3,1,false⟩] [7,2,7,7] [3,0,4,3,0,5,6,5] = ⟨3,4,12,#[3,1,3,3,1,0,2,1,0,2,3,2],#[1,2,3,0,5,6,7,8,9,10,11,4],#[1,1,2,3,4,4,4,5,5,6,6,7],#[11,11,59,59,1,2,10,1,2,19,19,10],#[2,3,3,4],#[true,false,false,false],false⟩ := by rfl
theorem c0_4reject4 : joinedTest 3 (table34[0]!) [⟨0,2,true⟩,⟨1,2,false⟩,⟨0,3,false⟩,⟨3,1,false⟩] [7,2,7,7] [3,0,4,3,0,5,6,5] = false := by
  unfold joinedTest
  rw [c0_4L4]
  all_goals decide +kernel
#print axioms c0_4reject4

private theorem c0_4L5 : strongLayout 3 (table34[0]!) [⟨0,2,true⟩,⟨1,2,false⟩,⟨0,3,false⟩,⟨3,1,false⟩] [7,2,7,7] [3,0,4,3,5,6,5,0] = ⟨3,4,12,#[3,1,3,3,1,0,2,1,2,3,2,0],#[1,2,3,0,5,6,7,8,9,10,11,4],#[1,1,2,3,4,4,4,5,6,6,7,7],#[11,11,59,59,1,2,10,10,19,19,2,1],#[2,3,3,4],#[true,false,false,false],false⟩ := by rfl
theorem c0_4reject5 : joinedTest 3 (table34[0]!) [⟨0,2,true⟩,⟨1,2,false⟩,⟨0,3,false⟩,⟨3,1,false⟩] [7,2,7,7] [3,0,4,3,5,6,5,0] = false := by
  unfold joinedTest
  rw [c0_4L5]
  all_goals decide +kernel
#print axioms c0_4reject5

end CurvedJ3.AuditSheets34
