import audit.Square34.C0_2_19

namespace CurvedJ3.AuditSheets34
open CurvedJ3.AuditGap CurvedJ3.AuditPort
set_option maxRecDepth 65536
set_option maxHeartbeats 3000000
private theorem c0_2L6 : strongLayout 3 (table34[0]!) [⟨0,2,true⟩,⟨0,3,false⟩,⟨1,2,false⟩,⟨3,1,false⟩] [7,4,7,7] [3,0,5,0,2,6,3,5] = ⟨3,4,12,#[3,2,3,3,1,0,2,0,1,3,1,2],#[1,2,3,0,5,6,7,8,9,10,11,4],#[1,1,2,3,4,4,5,5,5,5,6,7],#[19,19,59,59,1,2,2,1,11,11,10,10],#[2,3,3,4],#[true,false,false,false],false⟩ := by rfl
theorem c0_2reject6 : joinedTest 3 (table34[0]!) [⟨0,2,true⟩,⟨0,3,false⟩,⟨1,2,false⟩,⟨3,1,false⟩] [7,4,7,7] [3,0,5,0,2,6,3,5] = false := by
  unfold joinedTest
  rw [c0_2L6]
  all_goals decide +kernel
#print axioms c0_2reject6

private theorem c0_2L7 : strongLayout 3 (table34[0]!) [⟨0,2,true⟩,⟨0,3,false⟩,⟨1,2,false⟩,⟨3,1,false⟩] [7,4,7,7] [3,0,5,0,3,5,2,6] = ⟨3,4,12,#[3,2,3,3,1,0,2,0,1,2,1,3],#[1,2,3,0,5,6,7,8,9,10,11,4],#[1,1,2,3,4,4,5,5,6,7,7,7],#[19,19,59,59,1,2,2,1,10,10,11,11],#[2,3,3,4],#[true,false,false,false],false⟩ := by rfl
theorem c0_2reject7 : joinedTest 3 (table34[0]!) [⟨0,2,true⟩,⟨0,3,false⟩,⟨1,2,false⟩,⟨3,1,false⟩] [7,4,7,7] [3,0,5,0,3,5,2,6] = false := by
  unfold joinedTest
  rw [c0_2L7]
  all_goals decide +kernel
#print axioms c0_2reject7

private theorem c0_2L8 : strongLayout 3 (table34[0]!) [⟨0,2,true⟩,⟨0,3,false⟩,⟨1,2,false⟩,⟨3,1,false⟩] [7,4,7,7] [3,0,5,2,0,5,3,6] = ⟨3,4,12,#[3,2,3,3,1,0,2,1,0,2,1,3],#[1,2,3,0,5,6,7,8,9,10,11,4],#[1,1,2,3,4,4,5,5,5,6,7,7],#[19,19,59,59,1,2,10,1,2,10,11,11],#[2,3,3,4],#[true,false,false,false],false⟩ := by rfl
theorem c0_2reject8 : joinedTest 3 (table34[0]!) [⟨0,2,true⟩,⟨0,3,false⟩,⟨1,2,false⟩,⟨3,1,false⟩] [7,4,7,7] [3,0,5,2,0,5,3,6] = false := by
  unfold joinedTest
  rw [c0_2L8]
  all_goals decide +kernel
#print axioms c0_2reject8

private theorem c0_2L9 : strongLayout 3 (table34[0]!) [⟨0,2,true⟩,⟨0,3,false⟩,⟨1,2,false⟩,⟨3,1,false⟩] [7,4,7,7] [3,0,5,2,5,0,3,6] = ⟨3,4,12,#[3,2,3,3,1,0,2,1,2,0,1,3],#[1,2,3,0,5,6,7,8,9,10,11,4],#[1,1,2,3,4,4,5,5,6,6,7,7],#[19,19,59,59,1,2,10,10,2,1,11,11],#[2,3,3,4],#[true,false,false,false],false⟩ := by rfl
theorem c0_2reject9 : joinedTest 3 (table34[0]!) [⟨0,2,true⟩,⟨0,3,false⟩,⟨1,2,false⟩,⟨3,1,false⟩] [7,4,7,7] [3,0,5,2,5,0,3,6] = false := by
  unfold joinedTest
  rw [c0_2L9]
  all_goals decide +kernel
#print axioms c0_2reject9

private theorem c0_2L10 : strongLayout 3 (table34[0]!) [⟨0,2,true⟩,⟨0,3,false⟩,⟨1,2,false⟩,⟨3,1,false⟩] [7,4,7,7] [3,0,5,2,6,3,0,5] = ⟨3,4,12,#[3,2,3,3,1,0,2,1,3,1,0,2],#[1,2,3,0,5,6,7,8,9,10,11,4],#[1,1,2,3,4,4,5,5,5,6,6,7],#[19,19,59,59,1,2,10,11,11,1,2,10],#[2,3,3,4],#[true,false,false,false],false⟩ := by rfl
theorem c0_2reject10 : joinedTest 3 (table34[0]!) [⟨0,2,true⟩,⟨0,3,false⟩,⟨1,2,false⟩,⟨3,1,false⟩] [7,4,7,7] [3,0,5,2,6,3,0,5] = false := by
  unfold joinedTest
  rw [c0_2L10]
  all_goals decide +kernel
#print axioms c0_2reject10

end CurvedJ3.AuditSheets34
