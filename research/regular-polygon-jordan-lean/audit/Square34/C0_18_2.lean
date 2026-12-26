import audit.Square34.C0_18_1

namespace CurvedJ3.AuditSheets34
open CurvedJ3.AuditGap CurvedJ3.AuditPort
set_option maxRecDepth 65536
set_option maxHeartbeats 3000000
private theorem c0_18L2 : strongLayout 3 (table34[0]!) [⟨2,0,true⟩,⟨0,3,false⟩,⟨1,2,false⟩,⟨3,1,false⟩] [7,0,4,0,7,7] [3,5,2,5,3,6] = ⟨3,6,12,#[3,0,2,0,3,3,1,2,1,2,1,3],#[1,2,3,4,5,0,7,8,9,10,11,6],#[1,1,1,1,2,3,4,5,5,6,7,7],#[3,2,2,3,59,59,10,10,10,10,11,11],#[2,3,3,4],#[true,false,false,false],false⟩ := by rfl
theorem c0_18reject2 : joinedTest 3 (table34[0]!) [⟨2,0,true⟩,⟨0,3,false⟩,⟨1,2,false⟩,⟨3,1,false⟩] [7,0,4,0,7,7] [3,5,2,5,3,6] = false := by
  unfold joinedTest
  rw [c0_18L2]
  all_goals decide +kernel
#print axioms c0_18reject2

private theorem c0_18L3 : strongLayout 3 (table34[0]!) [⟨2,0,true⟩,⟨0,3,false⟩,⟨1,2,false⟩,⟨3,1,false⟩] [7,0,4,0,7,7] [3,5,2,6,3,5] = ⟨3,6,12,#[3,0,2,0,3,3,1,2,1,3,1,2],#[1,2,3,4,5,0,7,8,9,10,11,6],#[1,1,1,1,2,3,4,5,5,5,6,7],#[3,2,2,3,59,59,10,10,11,11,10,10],#[2,3,3,4],#[true,false,false,false],false⟩ := by rfl
theorem c0_18reject3 : joinedTest 3 (table34[0]!) [⟨2,0,true⟩,⟨0,3,false⟩,⟨1,2,false⟩,⟨3,1,false⟩] [7,0,4,0,7,7] [3,5,2,6,3,5] = false := by
  unfold joinedTest
  rw [c0_18L3]
  all_goals decide +kernel
#print axioms c0_18reject3

private theorem c0_18L4 : strongLayout 3 (table34[0]!) [⟨2,0,true⟩,⟨0,3,false⟩,⟨1,2,false⟩,⟨3,1,false⟩] [7,0,7,0,7,4] [3,2,3,5,6,5] = ⟨3,6,12,#[3,0,3,0,3,2,1,1,1,2,3,2],#[1,2,3,4,5,0,7,8,9,10,11,6],#[1,1,2,2,3,3,4,4,5,6,6,7],#[3,3,3,3,19,19,9,9,10,19,19,10],#[2,3,3,4],#[true,false,false,false],false⟩ := by rfl
theorem c0_18reject4 : joinedTest 3 (table34[0]!) [⟨2,0,true⟩,⟨0,3,false⟩,⟨1,2,false⟩,⟨3,1,false⟩] [7,0,7,0,7,4] [3,2,3,5,6,5] = false := by
  unfold joinedTest
  rw [c0_18L4]
  all_goals decide +kernel
#print axioms c0_18reject4

private theorem c0_18L5 : strongLayout 3 (table34[0]!) [⟨2,0,true⟩,⟨0,3,false⟩,⟨1,2,false⟩,⟨3,1,false⟩] [7,0,7,0,7,4] [3,2,5,6,5,3] = ⟨3,6,12,#[3,0,3,0,3,2,1,1,2,3,2,1],#[1,2,3,4,5,0,7,8,9,10,11,6],#[1,1,2,2,3,3,4,4,5,5,6,7],#[3,3,3,3,19,19,9,10,19,19,10,9],#[2,3,3,4],#[true,false,false,false],false⟩ := by rfl
theorem c0_18reject5 : joinedTest 3 (table34[0]!) [⟨2,0,true⟩,⟨0,3,false⟩,⟨1,2,false⟩,⟨3,1,false⟩] [7,0,7,0,7,4] [3,2,5,6,5,3] = false := by
  unfold joinedTest
  rw [c0_18L5]
  all_goals decide +kernel
#print axioms c0_18reject5

private theorem c0_18L6 : strongLayout 3 (table34[0]!) [⟨2,0,true⟩,⟨0,3,false⟩,⟨1,2,false⟩,⟨3,1,false⟩] [7,0,7,0,7,4] [3,5,2,5,3,6] = ⟨3,6,12,#[3,0,3,0,3,2,1,2,1,2,1,3],#[1,2,3,4,5,0,7,8,9,10,11,6],#[1,1,2,2,3,3,4,5,5,6,7,7],#[3,3,3,3,19,19,10,10,10,10,11,11],#[2,3,3,4],#[true,false,false,false],false⟩ := by rfl
theorem c0_18reject6 : joinedTest 3 (table34[0]!) [⟨2,0,true⟩,⟨0,3,false⟩,⟨1,2,false⟩,⟨3,1,false⟩] [7,0,7,0,7,4] [3,5,2,5,3,6] = false := by
  unfold joinedTest
  rw [c0_18L6]
  all_goals decide +kernel
#print axioms c0_18reject6

end CurvedJ3.AuditSheets34
